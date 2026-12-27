import RgdObserve

/-! Topological support for local vague convergence, via all continuous compactly supported test functions. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Filter Metric MeasureTheory Finset
open scoped Topology RealInnerProductSpace Real SchwartzMap FourierTransform ENNReal Pointwise
namespace Sharpness.Packing.Rigidity
open HalfMass
variable {d : ℕ} {r R T a b c ε δ D : ℝ} {S X Y : Set (Space d)}
variable {x y z u v : Space d} {s t : Finset (Space d)} {f : 𝓢(Space d, ℂ)}


/-- Basic open constraints on finitely many integrals of compactly supported functions. -/
def Cylinder (F : Set (Space d → ℝ)) (U : (Space d → ℝ) → Set ℝ)
    (S : Set (Space d)) : Prop := ∀ φ ∈ F, observe S φ ∈ U φ

def GoodTests (F : Set (Space d → ℝ)) (U : (Space d → ℝ) → Set ℝ) : Prop :=
  F.Finite ∧ ∀ φ ∈ F, Continuous φ ∧ HasCompactSupport φ ∧ IsOpen (U φ)

/-- The initial topology of the counting integrals on r-separated configurations. -/
def VagueOpen (r : ℝ) (P : Set (Space d) → Prop) : Prop :=
  ∀ S, Separated r S → P S → ∃ F U, GoodTests F U ∧ Cylinder F U S ∧
    ∀ X, Separated r X → Cylinder F U X → P X

theorem cylinder_open {F : Set (Space d → ℝ)} {U : (Space d → ℝ) → Set ℝ}
    (hg : GoodTests F U) : VagueOpen r (Cylinder F U) :=
  fun _ _ hc => ⟨F,U,hg,hc,fun _ _ => id⟩

theorem vague_probes (hr : 0 < r) (hs : Separated r S) (R : ℝ) (hε : 0 < ε) :
    ∃ F U, GoodTests F U ∧ Cylinder F U S ∧
      ∀ X, Separated r X → Cylinder F U X → Close R ε S X := by
  have htb := (isCompact_closedBall (0 : Space d) R).totallyBounded
  obtain ⟨Z,hZ,h⟩ := totallyBounded_iff.mp htb (ε/4) (by positivity)
  have hZ' := ball_subset_closedBall.trans h
  let F := (fun z => cone z (ε/2)) '' Z
  let U (φ : Space d → ℝ) := ball (observe S φ) (ε/4)
  refine ⟨F,U,⟨hZ.image _,?_⟩,fun φ _ => mem_ball_self (by positivity),?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact ⟨cone_continuous _ _,cone_compact _ _,isOpen_ball⟩
  intro X hx hc
  have htest (z : Space d) (hz : z ∈ Z) :
      |observe X (cone z (ε/2)) - observe S (cone z (ε/2))| < ε/4 := by
    rw [← Real.dist_eq]
    exact hc _ ⟨z,hz,rfl⟩
  exact ⟨near_implies_hits hr hs Z hZ' fun z hz => by linarith [(abs_lt.mp (htest z hz)).1],
    near_implies_hits hr hx Z hZ' fun z hz => (abs_lt.mp (htest z hz)).2⟩

theorem LocalOpen.vague {P : Set (Space d) → Prop} (hr : 0 < r)
    (ho : LocalOpen r P) : VagueOpen r P := by
  intro S hs hp
  obtain ⟨R,ε,_,he,h⟩ := ho S hs hp
  obtain ⟨F,U,hg,hc,ht⟩ := vague_probes hr hs R he
  exact ⟨F,U,hg,hc,fun X hx hX => h X hx (ht X hx hX)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Set (Space d)}

/-- It suffices to state the intensity identity on open balls centered at zero. -/
structure VagueStationary (μ : Measure Ω) (A : Ω → Set (Space d)) (r D : ℝ) : Prop where
  sep : ∀ ω, Separated r (A ω)
  intensity : ∀ R : ℝ, 0 < R → (∫ ω, number (A ω) R ∂μ) = D * vol d R
  invariant : ∀ P : Set (Space d) → Prop, VagueOpen r P → ∀ z : Space d,
    MeasurableSet {ω | P (viewed z (A ω))} ∧
      μ {ω | P (viewed z (A ω))} = μ {ω | P (A ω)}

def VagueSupport (μ : Measure Ω) (A : Ω → Set (Space d)) (r : ℝ)
    (S : Set (Space d)) : Prop :=
  Separated r S ∧ ∀ P : Set (Space d) → Prop, VagueOpen r P → P S → 0 < μ {ω | P (A ω)}

theorem VagueStationary.stationary (hr : 0 < r) (ha : VagueStationary μ A r D) :
    Stationary μ A r D :=
  ⟨ha.sep,ha.intensity,fun P ho => ha.invariant P (ho.vague hr)⟩

theorem VagueSupport.supported (hr : 0 < r) (ha : VagueStationary μ A r D)
    (hs : VagueSupport μ A r S) : Supported μ A r S := by
  refine ⟨hs.1,fun R ε _ he => ?_⟩
  obtain ⟨F,U,hg,hc,ht⟩ := vague_probes hr hs.1 R he
  have hp := hs.2 _ (cylinder_open hg) hc
  intro hn
  have hh : ∀ᵐ ω ∂μ, ¬ Cylinder F U (A ω) :=
    hn.mono fun ω hw hc' => hw (ht _ (ha.sep ω) hc')
  exact hp.ne' (by simpa [ae_iff] using hh)


#print axioms cylinder_open
#print axioms vague_probes
#print axioms LocalOpen.vague
#print axioms VagueStationary.stationary
#print axioms VagueSupport.supported
end Sharpness.Packing.Rigidity
