import Score

noncomputable section
namespace TM
open Matrix Finset
open scoped ComplexOrder MatrixOrder

def Positive (ι : Type) [Fintype ι] (a : Op ι) : Prop :=
  aᴴ = a ∧ ∀ v : ι → ℂ,
    0 ≤ (∑ i, ∑ j, star (v i) * a i j * v j).re

lemma Positive.nn {ι : Type} [Fintype ι] {M : Op ι} (hp : Positive ι M) : 0 ≤ M := by
  have h : M.IsHermitian := hp.1
  rw [Matrix.nonneg_iff_posSemidef,posSemidef_iff_dotProduct_mulVec]
  refine ⟨h,fun v => Complex.nonneg_iff.mpr ⟨?_,?_⟩⟩
  · simpa only [mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,mul_assoc] using hp.2 v
  · have a := congrArg Complex.im (h.star_dotProduct_mulVec_comm v v)
    rw [Complex.star_def,Complex.conj_im] at a
    linarith

variable {n d : ℕ} [NeZero d] {h : Fin n → ℕ}

def Biseparable (M : Op (Word n d)) : Prop :=
  ∃ (count : ℕ) (S : Fin count → Finset (Fin n))
    (P : (t : Fin count) → Op (Cut.L (S t) → ZMod d))
    (Q : (t : Fin count) → Op (Cut.R (S t) → ZMod d)),
    (∀ t, (S t).Nonempty ∧ (∃ i : Fin n, i ∉ S t) ∧
      Positive _ (P t) ∧ Positive _ (Q t)) ∧
    ∀ u v : Word n d, M u v =
      ∑ t, P t (fun i => u i.val) (fun i => v i.val) *
        Q t (fun i => u i.val) (fun i => v i.val)

lemma Biseparable.bound [NeZero n] (K : Enc h d) {ρ : Op (Input h)}
    (hr : 0 ≤ ρ) (ht : tr ρ = 1) (b : Word n d)
    {M : Op (Word n d)} (hb : Biseparable M) : Certified K ρ b M := by
  obtain ⟨count,S,P,Q,hpos,hval⟩ := hb
  have he : M = ∑ t, Cut.combine (S t) (P t) (Q t) := by
    ext u v
    rw [Matrix.sum_apply]
    exact hval u v
  rw [he]
  refine certified_sum _ fun t => ?_
  obtain ⟨hl,hr',hp,hq⟩ := hpos t
  exact certified_cut K hr ht b (S t) hl hr' hp.nn hq.nn

def encoders (r : Fin n → ZMod d → ZMod d → ℕ)
    (K : (i : Fin n) → (a b : ZMod d) →
      Fin (r i a b) → Matrix (ZMod d) (Fin (h i)) ℂ)
    (ht : ∀ i a b, (∑ t, (K i a b t)ᴴ * K i a b t) = 1) :
    Enc h d := fun i z => {
      R := Fin (r i z.1 z.2)
      K := K i z.1 z.2
      tp := ht i z.1 z.2
    }

lemma same_one (X : Type) [e : DecidableEq X] (u : DecidableEq X) :
    (letI : DecidableEq X := u; (1 : Op X)) = (letI : DecidableEq X := e; (1 : Op X)) := by
  cases Subsingleton.elim u e
  rfl

theorem frozen [NeZero n] (ρ : Op (Input h))
    (r : Fin n → ZMod d → ZMod d → ℕ)
    (K : (i : Fin n) → (a b : ZMod d) →
      Fin (r i a b) → Matrix (ZMod d) (Fin (h i)) ℂ)
    (M : Word n d → Op (Word n d))
    (hr : Positive _ ρ) (ht : ρ.trace = 1)
    (htp : ∀ i a b, (∑ t, (K i a b t)ᴴ * K i a b t) = 1)
    (hm : ∀ b, Positive _ (M b))
    (hs : ∑ b, M b = (letI : DecidableEq (Word n d) := Classical.decEq _; (1 : Op (Word n d))))
    (k : ℕ) [DecidablePred (fun b => Biseparable (M b))]
    (hk : k ≤ (univ.filter fun b => Biseparable (M b)).card) :
    (∑ x, ∑ y, outcome (encoders r K htp) ρ (M (win (x,y))) (x,y)) / (d:ℝ)^(2*n) ≤
      ((d:ℝ)^n - (k:ℝ) + (k:ℝ)/(d:ℝ)) / (d:ℝ)^n := by
  have ht' : tr ρ = 1 := by rw [tr,ht,Complex.one_re]
  refine game_bound _ hr.nn ht' M (fun b => (hm b).nn)
    (hs.trans (@same_one (Word n d) inferInstance (Classical.decEq _))) k _ hk ?_
  intro b hb
  exact Biseparable.bound _ hr.nn ht' b (mem_filter.mp hb).2

end TM
end
