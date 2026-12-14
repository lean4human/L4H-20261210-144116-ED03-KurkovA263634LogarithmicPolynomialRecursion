-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.Combinatorics.PowerSeries.KurkovA263634LogPolynomials

open D5.S3.Combinatorics.PowerSeries.KurkovA263634LogPolynomials

private theorem source_rows_agree (n k : ℕ) : KurkovA263634Target.R n k = R n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases n with _ | _ | n
    · rw [KurkovA263634Target.R, R]
    · rw [KurkovA263634Target.R, R]
    · rw [KurkovA263634Target.R, R, ih (n + 1) (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      have hleft : r.val + 1 < n + 2 := by have := r.isLt; omega
      have hright : n - r.val + 1 < n + 2 := by omega
      rw [ih _ hleft, ih _ hright]

theorem wishpool_solution : wishpool_target_prop := by
  have hfamily (L : ℕ → MvPolynomial ℕ ℚ) :
      KurkovA263634Target.IsSourceFamily L ↔ IsSourceFamily L := Iff.rfl
  obtain ⟨⟨L, hL⟩, hresult⟩ := result
  refine ⟨⟨L, (hfamily L).mpr hL⟩, ?_⟩
  intro L hL n hn
  rw [source_rows_agree]
  exact hresult L ((hfamily L).mp hL) n hn
