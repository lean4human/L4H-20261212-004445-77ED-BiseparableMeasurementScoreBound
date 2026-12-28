import Diagonal
import Split
import Fibers

noncomputable section
namespace TM
open Matrix Finset
open scoped ComplexOrder MatrixOrder

section
variable {X L R U V α : Type} [Fintype X] [Fintype L] [Fintype R] [Fintype U]
  [Fintype V] [Fintype α] [DecidableEq X] [DecidableEq L] [DecidableEq R]
  [DecidableEq U] [DecidableEq V]

lemma couple (D : α → Channel L U) (E : α → Channel R V) (e : X ≃ L × R)
    {P : Op U} {Q : Op V} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    {ρ : Op X} (hr : 0 ≤ ρ) (ht : tr ρ = 1)
    (d : ℝ) (g : α → α → ℝ)
    (h : ∀ z w, g z w = tr (ρ * pack e ((D z).pull P) ((E w).pull Q))) :
    2*d*(∑ z, g z z) ≤ d^2 * (tr P * tr Q) + ∑ z, ∑ w, g z w := by
  let F := fun z => pack e ((D z).pull P) 1
  let G := fun z => pack e 1 ((E z).pull Q)
  have prod (z w) : F z * G w = pack e ((D z).pull P) ((E w).pull Q) := by
    unfold F G
    rw [pack_mul,Matrix.one_mul,Matrix.mul_one]
  have comm (z w) : Commute (F z) (G w) := by
    show F z * G w = G w * F z
    rw [prod]; unfold G F
    rw [pack_mul,Matrix.one_mul,Matrix.mul_one]
  have b := diagonal_bound (F:=F) (G:=G) d (tr_nn hp) (tr_nn hq)
    (fun z => pack_nn _ ((D z).pull_nn hp) PosSemidef.one.nonneg)
    (fun z => pack_nn _ PosSemidef.one.nonneg ((E z).pull_nn hq))
    (fun z => pack_left _ ((D z).pull_le hp))
    (fun z => pack_right _ ((E z).pull_le hq)) comm
  have m (z w) : g z w = tr (ρ * (F z * G w)) := by rw [h,prod]
  have a := tr_mul_nn hr b
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
      Matrix.mul_smul,Matrix.sum_mul] at a
  have t : ∀ z, F z * (∑ w, G w) = ∑ w, F z * G w := fun z => Matrix.mul_sum _ _ _
  simp only [t,Matrix.mul_sum,tr,trace_sub,trace_add,trace_smul,trace_sum,Complex.sub_re,
    Complex.add_re,Complex.smul_re,Complex.re_sum,smul_eq_mul] at a
  simp only [m,tr]
  unfold tr at ht
  rw [ht,mul_one,mul_assoc (d^2)] at a
  exact sub_nonneg.mp a

end

abbrev Input {n : ℕ} (h : Fin n → ℕ) := (i : Fin n) → Fin (h i)
abbrev Enc {n : ℕ} (h : Fin n → ℕ) (d : ℕ) [NeZero d] :=
  (i : Fin n) → Pair d → Channel (Fin (h i)) (ZMod d)

variable {n d : ℕ} [NeZero d] {h : Fin n → ℕ}

def localMap (K : Enc h d) (p : Play n d) (i : Fin n) :=
  K i (p.1 i,p.2 i)

def message (K : Enc h d) (ρ : Op (Input h)) (p : Play n d) : Op (Word n d) :=
  (joint (localMap K p)).push ρ

def outcome (K : Enc h d) (ρ : Op (Input h)) (M : Op (Word n d)) (p : Play n d) :=
  tr (message K ρ p * M)

namespace Cut

abbrev L (S : Finset (Fin n)) := {i : Fin n // i ∈ S}
abbrev R (S : Finset (Fin n)) := {i : Fin n // i ∉ S}

def combine (S : Finset (Fin n)) (P : Op (L S → ZMod d)) (Q : Op (R S → ZMod d)) :
    Op (Word n d) :=
  pack (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => ZMod d)) P Q

variable (c : Cut n)

def first (K : Enc h d) (p : Play n d) (z : Pair d) :=
  joint (fun i : L c.S => localMap K (c.mix p z z) i.val)
def second (K : Enc h d) (p : Play n d) (z : Pair d) :=
  joint (fun i : R c.S => localMap K (c.mix p z z) i.val)
def cutInput (h : Fin n → ℕ) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ c.S) (fun i => Fin (h i))

lemma leftMap (K : Enc h d) (p : Play n d) (z w : Pair d) :
    (fun i : L c.S => localMap K (c.mix p z w) i.val) =
    (fun i : L c.S => localMap K (c.mix p z z) i.val) := by
  funext i
  have ne : i.val ≠ c.j := fun t => c.right (t ▸ i.property)
  apply congrArg (K i.val)
  simp only [mix,ite_eq_right ne,ite_eq_left i.property]

lemma rightMap (K : Enc h d) (p : Play n d) (z w : Pair d) :
    (fun i : R c.S => localMap K (c.mix p z w) i.val) =
    (fun i : R c.S => localMap K (c.mix p w w) i.val) := by
  funext i
  have ne : i.val ≠ c.i := fun t => i.property (t.symm ▸ c.left)
  apply congrArg (K i.val)
  simp only [mix,ite_eq_right ne,ite_eq_right i.property]

lemma cut_product (p : Fin n → Prop) [DecidablePred p]
    [a : Fintype {i // p i}] [b : Fintype {i // ¬ p i}] (f : Fin n → ℂ) :
    ∏ i, f i = (∏ i : {i // p i}, f i.val) * ∏ i : {i // ¬ p i}, f i.val := by
  let h := (Fintype.prod_subtype_mul_prod_subtype p f).symm
  convert h using 2 <;> congr 1 <;> exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)
def pullL (h : Fin n → ℕ) (P : Op (L c.S → ZMod d))
    (F : (i : L c.S) → Channel (Fin (h i.val)) (ZMod d)) := (joint F).pull P
def pullR (h : Fin n → ℕ) (Q : Op (R c.S → ZMod d))
    (G : (i : R c.S) → Channel (Fin (h i.val)) (ZMod d)) := (joint G).pull Q

lemma split_all (h : Fin n → ℕ)
    (F : (i : Fin n) → Channel (Fin (h i)) (ZMod d))
    (P : Op (L c.S → ZMod d)) (Q : Op (R c.S → ZMod d)) :
    (joint F).pull (combine c.S P Q) = pack (c.cutInput h)
        (c.pullL h P (fun i => F i.val))
        (c.pullR h Q (fun i => F i.val)) := by
  unfold combine cutInput pullL pullR
  refine split_pull _ _ _ _ _
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ c.S) (fun i => (F i).R)) ?_ P Q
  intro q
  ext u v
  exact cut_product (fun i => i ∈ c.S)
    (fun j => (F j).K (q j) (u j) (v j))

lemma wrap (K : Enc h d) (ρ : Op (Input h)) (M : Op (Word n d)) (p : Play n d) :
    outcome K ρ M p = tr (ρ * (joint (localMap K p)).pull M) :=
  (joint (localMap K p)).dual ρ M

lemma applyAt (K : Enc h d) (ρ : Op (Input h))
    (P : Op (L c.S → ZMod d)) (Q : Op (R c.S → ZMod d)) (p : Play n d) :
    outcome K ρ (combine c.S P Q) p =
      tr (ρ * pack (c.cutInput h)
        (c.pullL h P (fun i => localMap K p i.val))
        (c.pullR h Q (fun i => localMap K p i.val))) :=
  (wrap K ρ _ p).trans
    (congrArg (fun M : Op (Input h) => tr (ρ * M)) (c.split_all h (localMap K p) P Q))

lemma mixed (K : Enc h d) (ρ : Op (Input h))
    (P : Op (L c.S → ZMod d)) (Q : Op (R c.S → ZMod d))
    (p : Play n d) (z w : Pair d) :
    outcome K ρ (combine c.S P Q) (c.mix p z w) =
      tr (ρ * pack (c.cutInput h) ((c.first K p z).pull P) ((c.second K p w).pull Q)) := by
  refine (c.applyAt K ρ P Q _).trans (congrArg (fun M => tr (ρ * M)) ?_)
  exact congrArg₂ (pack (c.cutInput h))
    (congrArg (c.pullL h P) (c.leftMap K p z w))
    (congrArg (c.pullR h Q) (c.rightMap K p z w))

lemma trace_eq {S : Finset (Fin n)} {P : Op (L S → ZMod d)} (Q : Op (R S → ZMod d))
    (hp : 0 ≤ P) : tr (combine S P Q) = tr P * tr Q :=
  pack_trace (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => ZMod d)) (Q:=Q) hp

lemma at_play (K : Enc h d) {ρ : Op (Input h)} (hr : 0 ≤ ρ) (ht : tr ρ = 1)
    {P : Op (L c.S → ZMod d)} {Q : Op (R c.S → ZMod d)} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (p : Play n d) :
    2*(d:ℝ)*(∑ z : Pair d, outcome K ρ (combine c.S P Q) (c.mix p z z)) ≤
      (d:ℝ)^2 * tr (combine c.S P Q) +
        ∑ z : Pair d, ∑ w : Pair d, outcome K ρ (combine c.S P Q) (c.mix p z w) := by
  rw [trace_eq Q hp]
  exact couple (c.first K p) (c.second K p) (c.cutInput h) hp hq hr ht d
    (fun z w => outcome K ρ (combine c.S P Q) (c.mix p z w)) (c.mixed K ρ P Q p)

end Cut
end TM
end
