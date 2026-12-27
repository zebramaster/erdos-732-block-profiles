import Tiles
import Switch
import EmbedGrid
import Separation
import CountGrid
import Near
import Rates

/-!
# Counting profiles for every fixed minimum block size
No external assumptions. The proof uses a separated family of candidate
lines on a nearly square grid and small cliques with one optional missing edge.
-/

namespace E732
open Real Filter Topology

/-- The finite lower bound with all geometry discharged. -/
theorem finite_grid {k L M D n p : ℕ} (hs : GoodSizes k L M)
    (sep : ∀ p : ℕ, Nat.Prime p → D ≤ p →
      ∃ A : Finset (ZMod p), p ≤ D * A.card ∧ Separated M A)
    (hp : Nat.Prime p) (hn : n < p^2) (hd : D ≤ p)
    (hL : L+1 ≤ n/p) (hl : 2*L ≤ p) :
    ∃ a : ℕ, p ≤ D*a ∧ (a+1)^(n/p-1-M) ≤ (minProfiles n k).card := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,ha,hA⟩ := sep p hp hd
  obtain ⟨G⟩ := grid_exists (hs.1.trans hs.2.1) hn hL hl
  exact ⟨A.card,ha,grid_count G hs.1 (hs.2.1.trans hs.2.2.1) (G.ready_of_separated hs hA)⟩

/-- The two-sided estimate with a linear error in the square root. -/
theorem fixed_k_bounds {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      0 < (minProfiles n k).card ∧
      √(n:ℝ)*log (√(n:ℝ)) - C*√(n:ℝ) ≤ log ((minProfiles n k).card : ℝ) ∧
      log ((minProfiles n k).card : ℝ) ≤ √(n:ℝ)*log (√(n:ℝ)) + 23*√(n:ℝ) := by
  obtain ⟨L,M,hs⟩ := good_sizes hk
  obtain ⟨D,hd,sep⟩ := separated_exists M
  have hD : 0 ≤ log D := log_nonneg (by exact_mod_cast hd)
  refine ⟨(M:ℝ)+3+log D, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [above_primes, ht.eventually (eventually_ge_atTop (2*((L:ℝ)+1))),
    ht.eventually (eventually_ge_atTop (D:ℝ))] with n hpr hl hd'
  obtain ⟨p,hp,hn,hsp,hgap⟩ := hpr
  have hx : √(n:ℝ) ≤ p := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hn.le⟩
  have hx1 : 1 ≤ √(n:ℝ) := le_trans (by exact_mod_cast hd) hd'
  have hdp : D ≤ p := by exact_mod_cast hd'.trans hx
  obtain ⟨hl₁,hl₂,hm,hmg⟩ := row_estimate hp hn hl hsp hgap
  obtain ⟨a,ha,hc⟩ := finite_grid hs sep hp hn hdp hl₁ hl₂
  have hcard : (((a+1)^(n/p-1-M):ℕ):ℝ) ≤ (minProfiles n k).card := by exact_mod_cast hc
  have hnz : 0 < ((minProfiles n k).card:ℝ) := lt_of_lt_of_le (by positivity) hcard
  have ha' : √(n:ℝ) ≤ (D:ℝ)*a := hx.trans (by exact_mod_cast ha)
  exact ⟨by exact_mod_cast hnz, (lower_logs (M:=M) hx1 hd ha' hm hmg).trans
    (log_le_log (by positivity) hcard),upper_logs hx1 hnz⟩

/-- Sharp coefficient for each fixed k ≥ 2. -/
theorem fixed_k_limit {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => log ((minProfiles n k).card : ℝ) /
        (√(n:ℝ) * log n)) atTop (𝓝 (1/2 : ℝ)) := by
  obtain ⟨C,_,hC⟩ := fixed_k_bounds hk
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have lo : Tendsto (fun n : ℕ => (1:ℝ)/2 - C/log n) atTop (𝓝 (1/2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).sub
      ((tendsto_const_nhds (x := C)).div_atTop ht)
  have hi : Tendsto (fun n : ℕ => (1:ℝ)/2 + 23/log n) atTop (𝓝 (1/2 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/2)).add
      ((tendsto_const_nhds (x := (23:ℝ))).div_atTop ht)
  have both : ∀ᶠ n : ℕ in atTop,
      (1:ℝ)/2 - C/log n ≤ log ((minProfiles n k).card : ℝ) / (√(n:ℝ) * log n) ∧
      log ((minProfiles n k).card : ℝ) / (√(n:ℝ) * log n) ≤ (1:ℝ)/2 + 23/log n := by
    filter_upwards [hC,eventually_gt_atTop 1] with n h hn
    replace h := h.2
    rw [log_sqrt (Nat.cast_nonneg n)] at h
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hl := log_pos hn'
    have hh : 0 < √(n:ℝ) * log n := mul_pos (sqrt_pos.mpr (by linarith)) hl
    rw [le_div_iff₀ hh, div_le_iff₀ hh]
    constructor
    · apply le_trans _ h.1
      apply le_of_eq
      field_simp
    · apply le_trans h.2
      apply le_of_eq
      field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

#print axioms E732.fixed_k_bounds
#print axioms E732.fixed_k_limit
end E732