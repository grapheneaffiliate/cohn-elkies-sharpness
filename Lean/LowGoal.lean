import LowCertificate

/-! A theorem reducing the finite dual bound to integer witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace Sharpness.Packing.Li.Pack

theorem of_packed {w n d m q W D A S : ℕ} [NeZero n] {b : ℝ} {Q : List ℤ}
    (hm : 0 < m) (hn : n = m/2+1)
    (hq : 0 < q) (hqm : q ≤ m^2)
    (hw : 0 < w) (hW : 2 ≤ W) (hB : W ≤ 2^w)
    (hd : 0 < D) (hd' : D ≤ 2^52) (hrs : q ≤ half w)
    (hbox : half w - q + d*n^2 < 2^w)
    (hc : W * (n*D)^d + margins n d W D < half w)
    (hb : b < ((Real.sqrt q / 2)^d / ((W/2:ℕ):ℝ) * S) / (m:ℝ)^d)
    (mass : A % (place w 1-1) = S) (support : supportOk w n d q W A = true)
    (table : tableOk m D Q = true) (spec : transformOk w n d W D (cmat m Q) A = true) :
    Target d m q b := by
  obtain ⟨ha,h0,hf,hr,ht⟩ := support_spec hw (by omega : 0 < W) hB hrs hbox support
  let F : Grid n d → ℕ := unpack w A
  have hu : bounded n D (cmat m Q) := fun i j => (table_spec hm hd' table i j).1
  have hF : ∀ x, |(F x:ℤ)| ≤ W := by
    intro x
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (hf x).le
  have hK := transform_spec hw hd hu hc hF ha spec
  have hsum := nonneg hm (by omega : m/2 < n) hd hd' table hf hK
  let s := (Real.sqrt q / 2)^d / ((W/2:ℕ):ℝ)
  have hs : 0 ≤ s := by unfold s; positivity
  have hw0 : s * F 0 = (Real.sqrt q / 2)^d := by
    have hp : 0 < (W/2:ℕ) := by omega
    unfold F s
    rw [h0,div_mul_cancel₀ _ (by positivity)]
  refine reindex (certificate F s hq hqm hn.le hs hw0 hr hsum) ?_
  rw [total_weight]
  rw [mass] at ht
  refine hb.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hs)
    (by positivity))
  exact_mod_cast ht

#print axioms of_packed
end Sharpness.Packing.Li.Pack
