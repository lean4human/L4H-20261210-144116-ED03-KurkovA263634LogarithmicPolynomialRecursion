import Mathlib

open scoped BigOperators

noncomputable def KurkovA263634Target.sourceSeries : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk fun i =>
    if i = 0 then 1
    else MvPolynomial.C ((i.factorial : ℚ)⁻¹) * MvPolynomial.X i

def KurkovA263634Target.IsSourceFamily (L : ℕ → (MvPolynomial ℕ ℚ)) : Prop :=
  L 0 = 0 ∧
    (PowerSeries.logOf KurkovA263634Target.sourceSeries) = PowerSeries.mk (fun n =>
      MvPolynomial.C ((n.factorial : ℚ)⁻¹) * L n)

noncomputable def KurkovA263634Target.R : ℕ → ℕ → (MvPolynomial ℕ ℚ)
  | 0, _ => 0
  | 1, k => MvPolynomial.X k
  | m + 2, k =>
      KurkovA263634Target.R (m + 1) (k + 1) -
        ∑ r : Fin (m + 1),
          MvPolynomial.C (m.choose r.val : ℚ) *
            KurkovA263634Target.R (r.val + 1) k * KurkovA263634Target.R (m - r.val + 1) 1
termination_by n _ => n
decreasing_by
  all_goals simp_wf
  all_goals omega

def wishpool_target_prop : Prop :=
  (∃ L : ℕ → (MvPolynomial ℕ ℚ), KurkovA263634Target.IsSourceFamily L) ∧
    ∀ (L : ℕ → (MvPolynomial ℕ ℚ)), KurkovA263634Target.IsSourceFamily L →
      ∀ (n : ℕ), 1 ≤ n → KurkovA263634Target.R n 1 = L n
