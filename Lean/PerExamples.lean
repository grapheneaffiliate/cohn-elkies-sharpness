import PerScale
import Combined

/-! Nonempty exact-step examples and tests of the periodic reduction in both sharp dimensions. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory Module Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ComplexConjugate
namespace Sharpness.Packing.Periodic
open Horizon Horizon.Crystal
variable {d : ℕ} {X Y : Set (Space d)} {s t : Finset (Space d)}
variable {x y z w p : Space d} {r R a b ε : ℝ} {f g : Space d → ℂ}
variable {L J : Submodule ℤ (Space d)} {B C : Basis (Fin d) ℝ (Space d)}

theorem exact_examples (hd : d = 8 ∨ d = 24) :
    ∃ (L : Submodule ℤ (Space d)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      Reps L (L : Set (Space d)) {0} ∧ ExactSteps L {0} (L : Set (Space d)) 2 2 ∧
      ZLattice.covolume L volume = 1 ∧ Separated (unitRadius d) (L : Set (Space d)) := by
  obtain ⟨L,hL,hL',hi,hv,he,hs⟩ := normalized_example hd
  have ht (x : Space d) (hx : x ∈ L) : OnStep 2 x := by
    obtain ⟨n,hn⟩ := he _ hx
    exact ⟨n,by rw [Int.cast_natCast,hn]⟩
  exact ⟨L,hL,hL',singleton_reps L,⟨by norm_num,by norm_num,by norm_num,
    fun _ hx _ hy => ht _ (L.sub_mem hx hy),
    fun w hw => ht w ((self_dual_of_integral L hi hv w).mpr hw.1)⟩,hv,hs⟩

theorem activity_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Rigid.Params) (f : Space d → ℂ) (X : Set (Space d)) (s : Finset (Space d))
      (_ : DiscreteTopology (periods X)) (_ : IsZLattice ℝ (periods X)),
      P.r = unitRadius d ∧ Arithmetic P f X ∧ Reps (periods X) X s ∧
      ZLattice.covolume (periods X) volume = s.card ∧
      ∃ w, w ≠ (0:Space d) ∧ Active (periods X) s w ∧ 𝓕 f w = 0 := by
  obtain ⟨_,P,f,X,hp,h⟩ := arithmetic_of_equality (d:=d) (by omega)
    (by norm_num : 0 < (1:ℝ)) (MagicBridge.sharp hd 1 one_pos)
  let _ := period_discrete h.witness h.rooted
  let _ := period_lattice h.witness h.rooted
  let _ := hull_discrete h.witness h.rooted
  let _ := hull_lattice h.witness h.rooted
  obtain ⟨s,hs⟩ := reps_exist P.hr h.witness.sep (le_refl (periods X))
  obtain ⟨B,hB⟩ := lattice_frame (dual (hullZ X))
  let i : Fin d := ⟨0,by omega⟩
  have ha := hs.active_sub h.rooted (show B i ∈ dual (hullZ X) by rw [← hB];exact gen B i)
  exact ⟨P,f,X,s,inferInstance,inferInstance,hp,h,hs,intensity hs h.witness,
    B i,B.ne_zero i,ha,active_zero hs h.witness ha (B.ne_zero i)⟩

#print axioms exact_examples
#print axioms activity_examples
theorem paired_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Rigid.Params) (f : Space d → ℂ) (X : Set (Space d)) (a b : ℝ) (N n : ℕ)
      (_ : NeZero n) (s : Finset (Space d)), Data P f X a b N ∧ N ∣ n ∧
      Reps (mult (hullZ X) n) X s ∧
      ∀ e ∈ hullZ X, ∀ w ∈ dual (hullZ X), ∃ D E,
        Selected n D E (differences X) e w ∧ Selected n E D (live (hullZ X) s n) w e := by
  obtain ⟨_,P,f,X,a,b,N,_,h⟩ := data_of_equality (d:=d) (by omega)
    (by norm_num : 0 < (1:ℝ)) (MagicBridge.sharp hd 1 one_pos)
  obtain ⟨n,hn,hN,hs⟩ := h.motifs
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s,hr⟩ := hs n hn (dvd_refl _)
  let _ := hull_discrete h.ar.witness h.ar.rooted
  let _ := hull_lattice h.ar.witness h.ar.rooted
  exact ⟨P,f,X,a,b,N,n,inferInstance,s,h,hN,hr,fun _ he _ hw => hr.paired le_rfl h.ar.rooted he hw⟩

#print axioms paired_examples

theorem local_examples (hd : d = 8 ∨ d = 24) :
    ∃ (P : Rigid.Params) (f : Space d → ℂ) (X : Set (Space d)) (L : Submodule ℤ (Space d))
      (a b : ℝ) (N n : ℕ) (_ : NeZero n) (s : Finset (Space d)) (T E U D : ℕ),
      Ambient P f X L a b N ∧ Reps (mult L n) X s ∧ 2 ∣ n ∧ MeshPair X s L a b N n T E U D ∧
      step a T E * step (b*n^2) U D = 4 := by
  obtain ⟨hd',P,f,X,L,a,b,N,_,h⟩ := ambient_of_equality (d:=d) (by omega)
    (by norm_num : 0 < (1:ℝ)) (MagicBridge.sharp hd 1 one_pos)
  obtain ⟨m,hm,hN,hs⟩ := h.motifs
  let n := m*2
  have hn : 0 < n := Nat.mul_pos hm (by decide)
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s,hr⟩ := hs n hn (dvd_mul_right _ _)
  obtain ⟨T,E,U,D,ht⟩ := h.paired_mesh hd' hr (hN.trans (dvd_mul_right _ _))
  exact ⟨P,f,X,L,a,b,N,n,inferInstance,s,T,E,U,D,h,hr,dvd_mul_left _ _,ht,
    (ht.balance h.form.pos h.dualForm.pos h.prod).2.2⟩

#print axioms local_examples
end Sharpness.Packing.Periodic
