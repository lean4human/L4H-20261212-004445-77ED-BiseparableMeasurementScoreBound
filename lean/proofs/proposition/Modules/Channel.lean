import Forms

noncomputable section
namespace TM
open Matrix Finset
open scoped ComplexOrder MatrixOrder

structure Channel (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] where
  R : Type
  [fr : Fintype R]
  K : R → Matrix Y X ℂ
  tp : ∑ i, (K i)ᴴ * K i = 1


variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
instance channelIndices (C : Channel X Y) : Fintype C.R := C.fr

def Channel.pull (C : Channel X Y) (P : Op Y) : Op X :=
  ∑ i, (C.K i)ᴴ * P * C.K i

def Channel.push (C : Channel X Y) (P : Op X) : Op Y :=
  ∑ i, C.K i * P * (C.K i)ᴴ

namespace Channel
variable (C : Channel X Y)

lemma pull_nn {P : Op Y} (h : 0 ≤ P) : 0 ≤ C.pull P :=
  Finset.sum_nonneg fun i _ => (h.posSemidef.conjTranspose_mul_mul_same (C.K i)).nonneg

lemma push_nn {P : Op X} (h : 0 ≤ P) : 0 ≤ C.push P :=
  Finset.sum_nonneg fun i _ => (h.posSemidef.mul_mul_conjTranspose_same (C.K i)).nonneg

lemma dual (P : Op X) (Q : Op Y) : tr (C.push P * Q) = tr (P * C.pull Q) := by
  rw [tr,tr,push,pull,Matrix.sum_mul,Matrix.mul_sum,trace_sum,trace_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (C.K i)]
  simp only [Matrix.mul_assoc]

variable [DecidableEq Y]

lemma unit : C.pull 1 = 1 := by simpa only [pull,Matrix.mul_one] using C.tp

lemma trace (P : Op X) : tr (C.push P) = tr P := by
  simpa only [unit,Matrix.mul_one] using C.dual P 1

lemma pull_le {P : Op Y} (hp : 0 ≤ P) : 0 ≤ tr P • (1 : Op X) - C.pull P := by
  have h := C.pull_nn (tr_bound hp)
  simpa only [pull,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,sum_sub_distrib,← Finset.smul_sum,C.tp] using h

end Channel

variable {J : Type} [Fintype J] [DecidableEq J]
  {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {O : Type} [Fintype O]

def stack (C : (j : J) → Channel (I j) O) (q : (j : J) → (C j).R) :
    Matrix (J → O) ((j : J) → I j) ℂ :=
  fun u v => ∏ j, (C j).K (q j) (u j) (v j)

lemma complete (C : (j : J) → Channel (I j) O) :
    ∑ q, (stack C q)ᴴ * stack C q = 1 := by
  ext v w
  rw [Matrix.sum_apply]
  have value (q : (j : J) → (C j).R) :
      ((stack C q)ᴴ * stack C q) v w =
        ∏ j, (((C j).K (q j))ᴴ * (C j).K (q j)) (v j) (w j) := by
    simp only [Matrix.mul_apply,conjTranspose_apply,stack,star_prod,← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun j t => star ((C j).K (q j) t (v j)) *
      (C j).K (q j) t (w j))).symm
  simp only [value]
  rw [← Fintype.prod_sum (fun j t => (((C j).K t)ᴴ * (C j).K t) (v j) (w j))]
  simp only [← Matrix.sum_apply,Channel.tp,one_apply,Fintype.prod_ite_zero,prod_const_one]
  simp only [funext_iff]

def joint (C : (j : J) → Channel (I j) O) : Channel ((j : J) → I j) (J → O) where
  R := (j : J) → (C j).R
  K := stack C
  tp := complete C

end TM
end
