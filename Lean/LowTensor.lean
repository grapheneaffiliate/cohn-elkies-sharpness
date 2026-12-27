import LowDigits

/-! Coefficient extraction for the tensor indexed by a finite cube. -/
namespace Sharpness.Packing.Li.Pack
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset
abbrev Grid (n d : ℕ) := Fin d → Fin n

variable {w n d : ℕ}

def box (w : ℕ) (f : Grid n d → ℕ) : ℕ :=
  ∑ x, f x * place w (finFunctionFinEquiv x)

def ipack (w : ℕ) (f : Grid n d → ℤ) : ℤ :=
  ∑ x, f x * place w (finFunctionFinEquiv x)

def unpack (w A : ℕ) (x : Grid n d) := get (2^w) (finFunctionFinEquiv x) A

def flatten (f : Grid n d → ℕ) (k : ℕ) :=
  if hk : k < n^d then f (finFunctionFinEquiv.symm ⟨k,hk⟩) else 0

theorem box_eq (w : ℕ) (f : Grid n d → ℕ) :
    box w f = digits (2^w) (n^d) (flatten f) := by
  rw [digits,← Fin.sum_univ_eq_sum_range (fun i => flatten f i * (2^w)^i),
    ← finFunctionFinEquiv.sum_comp]
  unfold box
  refine sum_congr rfl (fun x _ => ?_)
  rw [flatten,dite_eq_left (finFunctionFinEquiv x).isLt,place_pow]
  rw [Fin.eta,Equiv.symm_apply_apply]

theorem box_bound {f : Grid n d → ℕ} (hf : ∀ x, f x < 2^w) :
    box w f < (2^w)^(n^d) := by
  rw [box_eq]
  apply digits_bound (by positivity)
  intro i hi
  simpa [flatten,hi] using hf (finFunctionFinEquiv.symm ⟨i,hi⟩)

theorem unpack_box {f : Grid n d → ℕ} (hf : ∀ x, f x < 2^w) (x : Grid n d) :
    unpack w (box w f) x = f x := by
  rw [unpack,box_eq,get_digits (by positivity) _ (finFunctionFinEquiv x).isLt]
  · rw [flatten,dite_eq_left (finFunctionFinEquiv x).isLt,Fin.eta,Equiv.symm_apply_apply]
  · intro i hi
    simpa [flatten,hi] using hf (finFunctionFinEquiv.symm ⟨i,hi⟩)

theorem box_unpack {A : ℕ} (ha : A < (2^w)^(n^d)) :
    box w (unpack (n:=n) (d:=d) w A) = A := by
  rw [box_eq]
  refine Eq.trans ?_ (digits_get (by positivity) ha)
  refine sum_congr rfl (fun i hi => ?_)
  rw [flatten,dite_eq_left (mem_range.mp hi),unpack,Equiv.apply_symm_apply]

theorem box_and {f g : Grid n d → ℕ} (hf : ∀ x, f x < 2^w) (hg : ∀ x, g x < 2^w) :
    (box w f &&& box w g) = box w (fun x => f x &&& g x) := by
  have h := Nat.and_le_left (m:=box w g) (n:=box w f)
  conv_lhs =>
    rw [← box_unpack (h.trans_lt (box_bound hf))]
  congr 1
  funext x
  change get _ _ _ = _
  rw [get_and]
  exact congrArg₂ (· &&& ·) (unpack_box hf x) (unpack_box hg x)

theorem box_repeated (hw : 0 < w) (n d c : ℕ) :
    box w (fun _ : Grid n d => c) = c * rep w (n^d) := by
  rw [box_eq,digits,rep_sum hw,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp [flatten,mem_range.mp hi]

theorem ipack_coe (w : ℕ) (f : Grid n d → ℕ) :
    ipack w (fun x => (f x : ℤ)) = box w f := by
  simp [ipack,box,Nat.cast_sum]

theorem ipack_repeated (hw : 0 < w) (n d : ℕ) (c : ℤ) :
    ipack w (fun _ : Grid n d => c) = c * rep w (n^d) := by
  have h : (∑ x : Grid n d, place w (finFunctionFinEquiv x)) = rep w (n^d) := by
    simpa [box] using box_repeated hw n d 1
  rw [ipack,← mul_sum,← Nat.cast_sum,h]

theorem ipack_offset (hw : 0 < w) (f : Grid n d → ℤ) (c : ℤ) :
    ipack w (fun x => f x + c) = ipack w f + c * rep w (n^d) := by
  rw [← ipack_repeated hw n d]
  simp only [ipack,add_mul,sum_add_distrib]

theorem ipack_box {f : Grid n d → ℤ} (hf : ∀ x, 0 ≤ f x) :
    ipack w f = (box w (fun x => (f x).toNat) : ℤ) := by
  rw [← ipack_coe]
  simp only [Int.toNat_of_nonneg (hf _)]

#print axioms unpack_box
#print axioms box_unpack
#print axioms box_and
#print axioms ipack_offset
#print axioms ipack_box
end Sharpness.Packing.Li.Pack
