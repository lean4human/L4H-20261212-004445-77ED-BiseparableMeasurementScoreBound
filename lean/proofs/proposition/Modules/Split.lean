import Channel

noncomputable section
namespace TM
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
variable {X Y L R U V : Type}

def pack (e : X ≃ L × R) (P : Op L) (Q : Op R) : Op X :=
  (P ⊗ₖ Q).submatrix e e

variable [Fintype X] [Fintype L] [Fintype R]

omit [Fintype X] in
lemma pack_nn (e : X ≃ L × R) {P : Op L} {Q : Op R} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ pack e P Q :=
  ((hp.posSemidef.kronecker hq.posSemidef).submatrix e).nonneg

lemma pack_mul (e : X ≃ L × R) (P P' : Op L) (Q Q' : Op R) :
    pack e P Q * pack e P' Q' = pack e (P*P') (Q*Q') := by
  rw [pack,pack,pack,submatrix_mul_equiv,mul_kronecker_mul]

lemma pack_trace (e : X ≃ L × R) {P : Op L} {Q : Op R} (hp : 0 ≤ P) :
    tr (pack e P Q) = tr P * tr Q := by
  have h : (pack e P Q).trace = (P ⊗ₖ Q).trace :=
    e.sum_comp (fun t => (P ⊗ₖ Q) t t)
  have hi := (Complex.nonneg_iff.mp hp.posSemidef.trace_nonneg).2.symm
  rw [tr,h,trace_kronecker,Complex.mul_re,hi,zero_mul,sub_zero]
  rfl

variable [DecidableEq X] [DecidableEq L] [DecidableEq R]

omit [Fintype X] [Fintype L] [Fintype R] in
lemma pack_one (e : X ≃ L × R) : pack e 1 1 = 1 := by
  rw [pack,one_kronecker_one,submatrix_one_equiv]

omit [Fintype X] in
lemma pack_left (e : X ≃ L × R) {P : Op L} {a : ℝ}
    (h : 0 ≤ a • (1 : Op L) - P) : 0 ≤ a • (1 : Op X) - pack e P 1 := by
  have eq : a • (1 : Op X) - pack e P 1 = pack e (a • 1 - P) 1 := by
    rw [← pack_one e]
    ext i j
    simp only [pack,Matrix.sub_apply,Matrix.smul_apply,submatrix_apply,kroneckerMap_apply]
    rw [sub_mul,smul_mul_assoc]
  rw [eq]
  exact pack_nn e h PosSemidef.one.nonneg

omit [Fintype X] in
lemma pack_right (e : X ≃ L × R) {Q : Op R} {a : ℝ}
    (h : 0 ≤ a • (1 : Op R) - Q) : 0 ≤ a • (1 : Op X) - pack e 1 Q := by
  have eq : a • (1 : Op X) - pack e 1 Q = pack e 1 (a • 1 - Q) := by
    rw [← pack_one e]
    ext i j
    simp only [pack,Matrix.sub_apply,Matrix.smul_apply,submatrix_apply,kroneckerMap_apply]
    rw [mul_sub,mul_smul_comm]
  rw [eq]
  exact pack_nn e PosSemidef.one.nonneg h

variable [Fintype Y] [Fintype U] [Fintype V]

lemma split_pull (C : Channel X Y) (D : Channel L U) (E : Channel R V)
    (e : X ≃ L × R) (f : Y ≃ U × V) (g : C.R ≃ D.R × E.R)
    (hk : ∀ q, C.K q = (D.K (g q).1 ⊗ₖ E.K (g q).2).submatrix f e)
    (P : Op U) (Q : Op V) :
    C.pull (pack f P Q) = pack e (D.pull P) (E.pull Q) := by
  let u (q : D.R) := (D.K q)ᴴ * P * D.K q
  let v (q : E.R) := (E.K q)ᴴ * Q * E.K q
  have h (q : C.R) : (C.K q)ᴴ * pack f P Q * C.K q = pack e (u (g q).1) (v (g q).2) := by
    rw [hk,pack,pack,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
      conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]
  rw [Channel.pull,Finset.sum_congr rfl (fun q _ => h q),
    g.sum_comp (fun t => pack e (u t.1) (v t.2)),Fintype.sum_prod_type]
  change _ = pack e (∑ q, u q) (∑ q, v q)
  ext i j
  simp only [pack,Matrix.sum_apply,submatrix_apply,kroneckerMap_apply,
    Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

end TM
end
