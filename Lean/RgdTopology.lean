import RgdMatch

/-! Two equivalent descriptions of the local topology on separated configurations. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


theorem Hits.mono (h : Hits T δ S X) (hR : R ≤ T) (he : δ ≤ ε) :
    Hits R ε S X := by
  intro x hx ht
  obtain ⟨y,hy,hd⟩ := h _ hx (ht.trans_le hR)
  exact ⟨y,hy,hd.trans_le he⟩

theorem Close.mono (h : Close T δ S X) (hR : R ≤ T) (he : δ ≤ ε) :
    Close R ε S X := ⟨h.1.mono hR he,h.2.mono hR he⟩

theorem LocalOpen.and {P Q : Set (Space d) → Prop} (hp : LocalOpen r P) (hq : LocalOpen r Q) :
    LocalOpen r (fun S => P S ∧ Q S) := by
  rintro S hs ⟨h1,h2⟩
  obtain ⟨R,ε,hR,he,hp'⟩ := hp S hs h1
  obtain ⟨T,δ,hT,hd,hq'⟩ := hq S hs h2
  refine ⟨max R T,min ε δ,by positivity,by positivity,fun X hx hc => ?_⟩
  exact ⟨hp' X hx (hc.mono (le_max_left _ _) (min_le_left _ _)),
    hq' X hx (hc.mono (le_max_right _ _) (min_le_right _ _))⟩

theorem test_open (hr : 0 < r) {φ : Space d → ℝ} (hc : Continuous φ)
    (ht : HasCompactSupport φ) {U : Set ℝ} (ho : IsOpen U) :
    LocalOpen r (fun S => observe S φ ∈ U) := by
  intro S hs hm
  obtain ⟨ε,he,h⟩ := isOpen_iff.mp ho (observe S φ) hm
  obtain ⟨R,δ,hR,hd,hn⟩ := observe_continuous hr hs ht hc he
  exact ⟨R,δ,hR,hd,fun X hx hc' => h (hn X hx hc')⟩

theorem cylinder_local (hr : 0 < r) {F : Set (Space d → ℝ)}
    {U : (Space d → ℝ) → Set ℝ} (hg : GoodTests F U) : LocalOpen r (Cylinder F U) := by
  obtain ⟨hF,hg⟩ := hg
  induction F, hF using Set.Finite.induction_on with
  | empty => exact fun _ _ _ => ⟨1,1,one_pos,one_pos,fun _ _ _ _ h => h.elim⟩
  | @insert φ F hn _ ih =>
    obtain ⟨hc,ht,ho⟩ := hg φ (Set.mem_insert _ _)
    have h := (test_open hr hc ht ho).and (ih fun ψ h => hg ψ (Set.mem_insert_of_mem _ h))
    have eq : Cylinder (insert φ F) U =
        fun S => observe S φ ∈ U φ ∧ Cylinder F U S := by
      funext S
      simp [Cylinder]
    rw [eq]
    exact h

theorem VagueOpen.matching (hr : 0 < r) {P : Set (Space d) → Prop}
    (ho : VagueOpen r P) : LocalOpen r P := by
  intro S hs hp
  obtain ⟨F,U,hg,hc,h⟩ := ho S hs hp
  obtain ⟨R,ε,hR,he,hh⟩ := cylinder_local hr hg S hs hc
  exact ⟨R,ε,hR,he,fun X hx hX => h X hx (hh X hx hX)⟩

theorem topology_iff (hr : 0 < r) (P : Set (Space d) → Prop) :
    VagueOpen r P ↔ LocalOpen r P := ⟨VagueOpen.matching hr,LocalOpen.vague hr⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}

theorem stationary_iff (hr : 0 < r) : VagueStationary μ A r D ↔ Stationary μ A r D :=
  ⟨VagueStationary.stationary hr,fun ha =>
    ⟨ha.sep,ha.intensity,fun P ho => ha.invariant P (ho.matching hr)⟩⟩

theorem support_iff (hr : 0 < r) (ha : Stationary μ A r D) :
    VagueSupport μ A r S ↔ Supported μ A r S :=
  ⟨VagueSupport.supported hr ((stationary_iff hr).mpr ha),
    fun hs => ⟨hs.1,fun _ ho => hs.positive ha (ho.matching hr)⟩⟩


#print axioms Hits.mono
#print axioms Close.mono
#print axioms LocalOpen.and
#print axioms test_open
#print axioms cylinder_local
#print axioms VagueOpen.matching
#print axioms topology_iff
#print axioms stationary_iff
#print axioms support_iff
end Sharpness.Packing.Rigidity
