import RgdTopology

/-!
# Local convergence of separated point sets

The space includes the empty set. Separation is fixed, and there are no
lattice constraints. Both the radius and the tolerance vary in the topology.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Filter Metric MeasureTheory
open scoped Topology RealInnerProductSpace Real ENNReal Pointwise
namespace Sharpness.Packing.Stability
open Rigidity
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)}

structure Config (d : ℕ) (r : ℝ) where
  pts : Set (Space d)
  sep : Separated r pts

@[ext] theorem Config.ext {U V : Config d r} (h : U.pts = V.pts) : U = V := by
  cases U
  cases V
  congr

instance : TopologicalSpace (Config d r) where
  IsOpen O := ∀ U ∈ O, ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧
    ∀ V : Config d r, Close R ε U.pts V.pts → V ∈ O
  isOpen_univ := fun _ _ => ⟨1,1,one_pos,one_pos,fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    rintro O P hO hP U ⟨ho,hp⟩
    obtain ⟨R,ε,hR,he,h₁⟩ := hO U ho
    obtain ⟨T,δ,hT,hd,h₂⟩ := hP U hp
    refine ⟨max R T,min ε δ,by positivity,by positivity,fun V h => ?_⟩
    exact ⟨h₁ V (h.mono (le_max_left _ _) (min_le_left _ _)),
      h₂ V (h.mono (le_max_right _ _) (min_le_right _ _))⟩
  isOpen_sUnion := by
    rintro O hO U ⟨P,hP,hu⟩
    obtain ⟨R,ε,hR,he,h⟩ := hO P hP U hu
    exact ⟨R,ε,hR,he,fun V hv => ⟨P,hP,h V hv⟩⟩

instance : MeasurableSpace (Config d r) := borel _
instance : BorelSpace (Config d r) := ⟨rfl⟩

theorem open_iff {O : Set (Config d r)} : IsOpen O ↔
    ∀ U ∈ O, ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧
      ∀ V : Config d r, Close R ε U.pts V.pts → V ∈ O := Iff.rfl

theorem open_local {P : Set (Space d) → Prop} (ho : LocalOpen r P) :
    IsOpen {U : Config d r | P U.pts} := by
  apply open_iff.mpr
  intro U hu
  obtain ⟨R,ε,hR,he,h⟩ := ho U.pts U.sep hu
  exact ⟨R,ε,hR,he,fun V => h _ V.sep⟩

theorem close_nhds (hr : 0 < r) (U : Config d r) (R : ℝ) (he : 0 < ε) :
    {V : Config d r | Close R ε U.pts V.pts} ∈ 𝓝 U := by
  obtain ⟨F,W,hg,hc,ht⟩ := vague_probes hr U.sep R he
  exact mem_of_superset ((open_local ((cylinder_open hg).matching hr)).mem_nhds
    (show U ∈ {V : Config d r | Cylinder F W V.pts} from hc))
    (fun V hv => ht _ V.sep hv)

theorem near_self (S : Set (Space d)) (R : ℝ) (he : 0 < ε) : Close R ε S S := by
  have h : Hits R ε S S := fun x hx _ => ⟨x,hx,by simpa⟩
  exact ⟨h,h⟩

theorem compose_hits (he : 0 < ε) (h : Hits (R+ε) (ε/2) S X) (h' : Hits (R+ε) (ε/2) X Y) :
    Hits R ε S Y := by
  intro x hx hr
  obtain ⟨y,hy,hy'⟩ := h x hx (by linarith)
  obtain ⟨z,hz,hz'⟩ := h' y hy (by linarith [dist_triangle y x 0,dist_zero_right y,dist_zero_right x,dist_comm x y])
  exact ⟨z,hz,by linarith [dist_triangle x y z]⟩

theorem compose_close (he : 0 < ε)
    (h : Close (R+ε) (ε/2) S X) (h' : Close (R+ε) (ε/2) X Y) : Close R ε S Y :=
  ⟨compose_hits he h.1 h'.1,compose_hits he h'.2 h.2⟩

theorem eq_of_all_close (hr : 0 < r) (U V : Config d r)
    (h : ∀ R ε : ℝ, 0 < ε → Close R ε U.pts V.pts) : U = V := by
  have sub (A B : Config d r) (ha : ∀ R ε : ℝ, 0 < ε → Hits R ε A.pts B.pts) :
      A.pts ⊆ B.pts := by
    intro x hx
    rw [← (isClosed_of_pairwise_le_dist hr B.sep).closure_eq,Metric.mem_closure_iff]
    exact fun ε he => ha (‖x‖+1) ε he x hx (by linarith)
  exact Config.ext (Set.Subset.antisymm
    (sub U V fun R ε he => (h R ε he).1) (sub V U fun R ε he => (h R ε he).2))

instance [h : Fact (0 < r)] : T2Space (Config d r) := by
  apply t2Space_iff_nhds.mpr
  intro U V hne
  have hn := mt (eq_of_all_close h.out U V) hne
  push Not at hn
  obtain ⟨R,ε,he,hno⟩ := hn
  refine ⟨_,close_nhds h.out U (R+ε) (half_pos he),_,
    close_nhds h.out V (R+ε) (half_pos he),Set.disjoint_left.mpr ?_⟩
  intro W hw hw'
  exact hno (compose_close he hw ⟨hw'.2,hw'.1⟩)

#print axioms open_local
#print axioms close_nhds
#print axioms compose_close
#print axioms eq_of_all_close
end Sharpness.Packing.Stability
