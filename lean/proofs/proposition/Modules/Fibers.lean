import Mathlib

noncomputable section
namespace TM
open Finset

abbrev Word (n d : ℕ) := Fin n → ZMod d
abbrev Play (n d : ℕ) := Word n d × Word n d
abbrev Pair (d : ℕ) := ZMod d × ZMod d

variable {n d : ℕ} [NeZero n] [NeZero d]

omit [NeZero n] in
lemma count_words : Fintype.card (Word n d) = d^n := by
  simp [Word,ZMod.card]

def win (p : Play n d) : Word n d :=
  fun j => if j=0 then ∑ i, p.1 i else p.2 j - p.2 0

abbrev Good (b : Word n d) := {p : Play n d // win p = b}

omit [NeZero d] in
lemma sum_win {b : Word n d} (p : Good b) : ∑ i, p.val.1 i = b 0 := by
  simpa only [win,ite_true] using congrFun p.property 0

def offset (b : Word n d) (j : Fin n) := if j=0 then (0 : ZMod d) else b j

omit [NeZero d] in
lemma diff_win {b : Word n d} (p : Good b) (j : Fin n) :
    p.val.2 j - p.val.2 0 = offset b j := by
  by_cases h : j=0
  · simp [h,offset]
  simpa only [win,offset,ite_eq_right h] using congrFun p.property j

lemma count_good (b : Word n d) : Fintype.card (Good b) ≤ d^n := by
  let f : Good b → Word n d := fun p j => if j=0 then p.val.2 0 else p.val.1 j
  rw [← count_words (n:=n) (d:=d)]
  refine Fintype.card_le_of_injective f ?_
  intro p q e
  have h0 : p.val.2 0 = q.val.2 0 := by simpa [f] using congrFun e 0
  refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · have away (r : Fin n) (hr : r ≠ 0) : p.val.1 r = q.val.1 r := by
      simpa [f,hr] using congrFun e r
    by_cases h : j=0
    · subst j
      have s := (sum_win p).trans (sum_win q).symm
      have a : ∑ i ∈ univ.erase (0 : Fin n), p.val.1 i =
          ∑ i ∈ univ.erase (0 : Fin n), q.val.1 i :=
        sum_congr rfl fun i hi => away i (mem_erase.mp hi).1
      rw [← sum_erase_add _ _ (mem_univ 0),← sum_erase_add _ q.val.1 (mem_univ 0),a] at s
      exact add_left_cancel s
    exact away j h
  · have t := (diff_win p j).trans (diff_win q j).symm
    rw [h0] at t
    simpa using t

structure Cut (n : ℕ) where
  S : Finset (Fin n)
  i : Fin n
  j : Fin n
  left : i ∈ S
  right : j ∉ S

namespace Cut
variable (c : Cut n)

def mix (p : Play n d) (z w : Pair d) : Play n d :=
  (fun r => p.1 r + (if r=c.i then z.1 else 0) - (if r=c.j then w.1 else 0),
   fun r => p.2 r + if r ∈ c.S then z.2 else w.2)

omit [NeZero n] [NeZero d] in
lemma sum_mix (p : Play n d) (z w : Pair d) :
    ∑ r, (c.mix p z w).1 r = (∑ r, p.1 r) + z.1 - w.1 := by
  simp [mix,sum_sub_distrib,sum_add_distrib]

omit [NeZero d] in
lemma fixed (p : Play n d) (z : Pair d) : win (c.mix p z z) = win p := by
  funext r
  simp [win,mix,sum_sub_distrib,sum_add_distrib]

omit [NeZero n] [NeZero d] in
lemma cancel {p q : Play n d} {z w : Pair d}
    (h : c.mix p z w = c.mix q z w) : p=q := by
  refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
  · simpa [mix] using congrFun (congrArg Prod.fst h) r
  · simpa [mix] using congrFun (congrArg Prod.snd h) r

omit [NeZero d] in
lemma inject (b : Word n d) (z : Pair d) :
    Function.Injective (fun u : Good b × Pair d => c.mix u.1.val z u.2) := by
  rintro ⟨p,w⟩ ⟨q,v⟩ h
  change c.mix p.val z w = c.mix q.val z v at h
  have a := congrArg (fun x : Play n d => ∑ i, x.1 i) h
  rw [c.sum_mix,c.sum_mix,sum_win p,sum_win q] at a
  have ew : w.1=v.1 := by simpa using a
  have r := congrFun (congrArg Prod.snd h) c.i
  have s := congrFun (congrArg Prod.snd h) c.j
  simp only [mix,ite_eq_left c.left,ite_eq_right c.right,add_left_inj] at r s
  have t : p.val.2 c.j = q.val.2 c.j := by
    linear_combination (diff_win p c.j) - (diff_win q c.j) - (diff_win p c.i) +
      (diff_win q c.i) + r
  rw [t] at s
  have he : w = v := Prod.ext ew (add_left_cancel s)
  subst v
  exact Prod.ext (Subtype.ext (c.cancel h)) rfl

lemma sum_diag (b : Word n d) (z : Pair d) (f : Play n d → ℝ) :
    ∑ p : Good b, f (c.mix p.val z z) = ∑ p : Good b, f p.val := by
  let g : Good b → Good b := fun p => ⟨c.mix p.val z z,(c.fixed _ _).trans p.property⟩
  have hinj : Function.Injective g := fun p q e =>
    Subtype.ext (c.cancel (z:=z) (w:=z) (congrArg Subtype.val e))
  exact Fintype.sum_equiv (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)) _ _
    (fun _ => rfl)

lemma sum_mixed (b : Word n d) (z : Pair d) (f : Play n d → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ p : Good b, ∑ w : Pair d, f (c.mix p.val z w)) ≤ ∑ p, f p := by
  classical
  let g : Good b × Pair d → Play n d := fun u => c.mix u.1.val z u.2
  have t := sum_le_sum_of_subset_of_nonneg (f:=f) (subset_univ (univ.image g))
    (fun p _ _ => hf p)
  rw [sum_image (c.inject b z).injOn,Fintype.sum_prod_type] at t
  exact t

end Cut
end TM
end
