import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∀ n d k : ℕ, (hn : 2 ≤ n) → (hd : 2 ≤ d) → k ≤ d ^ n →
    letI : NeZero n := NeZero.of_pos (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hn)
    letI : NeZero d := NeZero.of_pos (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hd)
    let Output := Fin n → ZMod d
    letI : Fintype Output := inferInstanceAs (Fintype (Fin n → ZMod d))
    letI : DecidableEq Output := Classical.decEq Output
    let positive (ι : Type) [Fintype ι] (a : Matrix ι ι ℂ) : Prop :=
      a.conjTranspose = a ∧
        ∀ v : ι → ℂ,
          0 ≤ (Finset.univ.sum fun i : ι =>
            Finset.univ.sum fun j : ι => star (v i) * a i j * v j).re
    let biseparable (effect : Matrix Output Output ℂ) : Prop :=
      ∃ (count : ℕ) (cut : Fin count → Finset (Fin n))
        (left : (t : Fin count) →
          Matrix ({i : Fin n // i ∈ cut t} → ZMod d) ({i : Fin n // i ∈ cut t} → ZMod d) ℂ)
        (right : (t : Fin count) →
          Matrix ({i : Fin n // i ∉ cut t} → ZMod d) ({i : Fin n // i ∉ cut t} → ZMod d) ℂ),
        (∀ t, (cut t).Nonempty ∧ (∃ i : Fin n, i ∉ cut t) ∧
          positive _ (left t) ∧ positive _ (right t)) ∧
        ∀ u v : Output, effect u v =
          Finset.univ.sum fun t : Fin count =>
            left t (fun i => u i.val) (fun i => v i.val) *
              right t (fun i => u i.val) (fun i => v i.val)
    let winningOutcome (x y : Output) : Output :=
      fun j => if j = 0 then Finset.univ.sum x else y j - y 0
    ∀ (h : Fin n → ℕ), (∀ i, 0 < h i) →
      let Input := (i : Fin n) → Fin (h i)
      letI : Fintype Input := inferInstanceAs (Fintype ((i : Fin n) → Fin (h i)))
      letI : DecidableEq Input := Classical.decEq Input
      ∀ (ρ : Matrix Input Input ℂ)
        (r : Fin n → ZMod d → ZMod d → ℕ)
        (K : (i : Fin n) → (a b : ZMod d) →
          Fin (r i a b) → Matrix (ZMod d) (Fin (h i)) ℂ)
        (M : Output → Matrix Output Output ℂ),
        let encoded (x y : Output) : Matrix Output Output ℂ :=
          Finset.univ.sum fun q : (i : Fin n) → Fin (r i (x i) (y i)) =>
            let jointK : Matrix Output Input ℂ :=
              fun u v => Finset.univ.prod fun i : Fin n => K i (x i) (y i) (q i) (u i) (v i)
            jointK * ρ * jointK.conjTranspose
        positive Input ρ → Matrix.trace ρ = 1 →
        (∀ i a b, (Finset.univ.sum fun t : Fin (r i a b) =>
          (K i a b t).conjTranspose * K i a b t) = 1) →
        (∀ b, positive Output (M b)) → (Finset.univ.sum M) = 1 →
        k ≤ (Finset.univ.filter fun b : Output => biseparable (M b)).card →
        (Finset.univ.sum fun x : Output =>
          Finset.univ.sum fun y : Output =>
            (Matrix.trace (encoded x y * M (winningOutcome x y))).re) / (d : ℝ) ^ (2 * n) ≤
          ((d : ℝ) ^ n - (k : ℝ) + (k : ℝ) / (d : ℝ)) / (d : ℝ) ^ n
