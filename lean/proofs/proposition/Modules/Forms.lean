import Mathlib

noncomputable section
namespace TM
open Matrix
open scoped ComplexOrder MatrixOrder

abbrev Op (ι : Type) := Matrix ι ι ℂ
abbrev Vec (ι : Type) := ι → ℂ
def tr {ι : Type} [Fintype ι] (X : Op ι) := X.trace.re
variable {ι : Type} [Fintype ι]

def ip (v w : Vec ι) := (star v ⬝ᵥ w).re

lemma flip (v w : Vec ι) : ip v w = ip w v := by
  rw [ip,ip,star_dotProduct v w,Complex.star_def,Complex.conj_re]

lemma plus (u v w : Vec ι) : ip u (v+w) = ip u v + ip u w := by
  rw [ip,dotProduct_add,Complex.add_re]; rfl

lemma minus (u v w : Vec ι) : ip u (v-w) = ip u v - ip u w := by
  rw [ip,dotProduct_sub,Complex.sub_re]; rfl

lemma scale (u v : Vec ι) (r : ℝ) : ip u (r • v) = r * ip u v := by
  rw [ip,dotProduct_smul,Complex.smul_re]; rfl

lemma move {X : Op ι} (hx : X.IsHermitian) (u v : Vec ι) :
    ip (X *ᵥ u) v = ip u (X *ᵥ v) := by
  rw [ip,ip,star_mulVec,hx.eq,dotProduct_mulVec]

lemma sumip {α : Type} [Fintype α] (u : Vec ι) (f : α → Op ι) (v : Vec ι) :
    ip u ((∑ i, f i) *ᵥ v) = ∑ i, ip u (f i *ᵥ v) := by
  simp only [ip,Matrix.sum_mulVec,dotProduct_sum,Complex.re_sum]

lemma ps {X : Op ι} (hx : 0 ≤ X) (v : Vec ι) : 0 ≤ ip v (X *ᵥ v) :=
  (Complex.nonneg_iff.mp (hx.posSemidef.dotProduct_mulVec_nonneg v)).1

lemma ip_nn (v : Vec ι) : 0 ≤ ip v v := by
  classical
  simpa only [one_mulVec] using ps (Matrix.PosSemidef.one (n:=ι) (R:=ℂ)).nonneg v

lemma tr_nn {X : Op ι} (hx : 0 ≤ X) : 0 ≤ tr X :=
  (Complex.nonneg_iff.mp hx.posSemidef.trace_nonneg).1

lemma tr_mul_nn {X Y : Op ι} (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ tr (X*Y) := by
  classical
  let S := CFC.sqrt X
  have hs : Sᴴ = S := (CFC.sqrt_nonneg X).posSemidef.isHermitian.eq
  have e : S*S = X := by rw [← sq]; exact CFC.sq_sqrt X
  have v := tr_nn (hy.posSemidef.conjTranspose_mul_mul_same S).nonneg
  rw [hs,tr,trace_mul_cycle,e] at v
  exact v

variable [DecidableEq ι]

lemma spectrum_test {X : Op ι} (hx : X.IsHermitian)
    (test : ∀ (v : Vec ι) (r : ℝ), ip v v = 1 → X *ᵥ v = r • v → 0 ≤ r) :
    0 ≤ X := by
  rw [Matrix.nonneg_iff_posSemidef,hx.posSemidef_iff_eigenvalues_nonneg]
  intro j
  refine test _ _ ?_ (hx.mulVec_eigenvectorBasis j)
  have h := hx.eigenvectorBasis.inner_eq_ite j j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm,ite_eq_left rfl] at h
  rw [ip,h,Complex.one_re]

lemma tr_bound {X : Op ι} (hx : 0 ≤ X) : 0 ≤ tr X • (1 : Op ι) - X := by
  have hs : (tr X • (1 : Op ι) - X).IsHermitian := by
    simp only [Matrix.IsHermitian,conjTranspose_sub,conjTranspose_smul,
      star_trivial,conjTranspose_one,hx.posSemidef.isHermitian.eq]
  apply spectrum_test hs
  intro v r hv h
  have u := hx.posSemidef.isHermitian
  have ev : X *ᵥ v = (tr X - r) • v := by
    rw [sub_mulVec,smul_mulVec,one_mulVec] at h
    rw [sub_smul,eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]; exact h.symm
  have hv0 : v ≠ 0 := by
    intro e; rw [e,ip] at hv; simp at hv
  have eig : ∃ j, u.eigenvalues j = tr X - r := by
    rw [← Set.mem_range,← u.spectrum_real_eq_range_eigenvalues]
    apply spectrum.of_algebraMap_mem ℂ
    rw [← Matrix.spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hv0⟩
    rw [Matrix.toLin'_apply,ev]
    ext i
    simp only [Pi.smul_apply, Complex.real_smul,smul_eq_mul]; rfl
  obtain ⟨j,hj⟩ := eig
  have ht' : tr X = ∑ i, u.eigenvalues i := by
    rw [tr,u.trace_eq_sum_eigenvalues,Complex.re_sum]
    simp
  have hle := Finset.single_le_sum (f:=u.eigenvalues)
    (fun i _ => hx.posSemidef.eigenvalues_nonneg i) (Finset.mem_univ j)
  rw [hj,← ht'] at hle
  linarith

lemma sq_le {A : Op ι} {a : ℝ} (h : 0 ≤ A) (ha : 0 ≤ a • (1 : Op ι) - A)
    (v : Vec ι) : ip (A *ᵥ v) (A *ᵥ v) ≤ a * ip v (A *ᵥ v) := by
  have eq : Commute A (a • (1 : Op ι) - A) := by
    show A * _ = _ * A
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one]
  have e := ps (Commute.mul_nonneg h ha eq) v
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,sub_mulVec,smul_mulVec,
    ← mulVec_mulVec,minus,scale,← move h.posSemidef.isHermitian v (A *ᵥ v)] at e
  exact sub_nonneg.mp e

end TM
end
