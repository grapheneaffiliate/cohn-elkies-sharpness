import Sharpness.Asym
import Mathlib.RingTheory.PowerSeries.Basic

/-! Exchanging theta factors for every polynomial by differences of
shifted summation formulas, without a density argument. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Finset PowerSeries
namespace Sharpness.Packing.Asym
local notation "S" => PowerSeries ℝ

variable {d h : ℕ} {p : ℕ → Space d} {A B C U V : S}

def coeffs (X : S) (j : ℕ) := X.coeff j
def Pair (p : ℕ → Space d) (X Y : S) := Formula (coeffs X) (coeffs Y) p p

theorem Pair.sub (h₁ : Pair p A B) (h₂ : Pair p U V) : Pair p (A-U) (B-V) := by
  intro f hf
  have hh := (h₁ f hf).sub (h₂ f hf)
  rw [sub_zero] at hh
  apply hh.congr_fun
  intro n
  simp only [coeffs,map_sub]
  ring

theorem by_blocks (s : Finset (Fin h)) (X Y : S) :
    (∏ j : Fin h, if decide (j ∈ s) then X else Y) = Y^(h-s.card)*X^s.card := by
  have h₁ : univ.filter (fun j => j ∈ s) = s := by ext; simp
  have h₂ : (univ.filter (fun j => j ∉ s)).card = h-s.card := by
    have hh := card_filter_add_card_filter_not (s := univ) (fun j => j ∈ s)
    rw [h₁,card_univ,Fintype.card_fin] at hh
    omega
  simp only [decide_eq_true_eq]
  rw [prod_ite,prod_const,prod_const,h₁,h₂,mul_comm]

def BlockLaw (h : ℕ) (p : ℕ → Space d) (A B C : S) : Prop :=
  ∀ s : Fin h → Bool, Pair p (∏ i, if s i then C else A) (∏ i, if s i then B else A)

theorem exchange_step (hab : A = B+C) (hb : BlockLaw h p A B C)
    (j k : ℕ) (hj : j+k ≤ h) :
    Pair p (B^j*A^(h-(j+k))*C^k) (C^j*A^(h-(j+k))*B^k) := by
  induction j generalizing k with
  | zero =>
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show k ≤ (univ : Finset (Fin h)).card by
      rw [card_univ,Fintype.card_fin]; omega)
    have hh := hb (fun i => decide (i ∈ s))
    rw [by_blocks,by_blocks,hs] at hh
    simpa only [pow_zero,one_mul,zero_add] using hh
  | succ j ih =>
    have he := (ih k (by omega)).sub (ih (k+1) (by omega))
    rw [show h-(j+k) = h-(j+1+k)+1 by omega,
        show h-(j+(k+1)) = h-(j+1+k) by omega] at he
    convert he using 1 <;> rw [hab] <;> ring

theorem exchange_monomial (hab : A = B+C) (hb : BlockLaw h p A B C)
    (k : ℕ) (hk : k ≤ h) :
    Pair p (B^(h-k)*C^k) (C^(h-k)*B^k) := by
  have he := exchange_step hab hb (h-k) k (by omega)
  simpa only [Nat.sub_add_cancel hk,tsub_self,pow_zero,mul_one] using he

def homogeneous (h : ℕ) (w : ℕ → ℝ) (X Y : S) : S :=
  ∑ i ∈ range (h+1), w i • (X^(h-i)*Y^i)

theorem exchange (hab : A = B+C) (hb : BlockLaw h p A B C) (w : ℕ → ℝ) :
    Pair p (homogeneous h w B C) (homogeneous h w C B) := by
  have he := linear (range (h+1)) w
    (fun k => coeffs (B^(h-k)*C^k))
    (fun k => coeffs (C^(h-k)*B^k))
    (p:=p) (q:=p)
    (fun k hk => exchange_monomial hab hb k (Nat.le_of_lt_succ (mem_range.mp hk)))
  have hc (X Y : S) : coeffs (homogeneous h w X Y) =
      fun j => ∑ i ∈ range (h+1), w i * coeffs (X^(h-i)*Y^i) j := by
    funext j
    simp [coeffs,homogeneous]
  rw [Pair,hc,hc]
  exact he

#print axioms Pair.sub
#print axioms by_blocks
#print axioms exchange_step
#print axioms exchange_monomial
#print axioms exchange
end Sharpness.Packing.Asym
