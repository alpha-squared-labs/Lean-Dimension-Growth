/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularFrequencyWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarAggregate
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTrace
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! A fixed nonopposite scalar pair in the nine-variable fourth-moment argument. Pull the moment supports
and the weight bounds back to the original covector after the barycentric
translation and the six completed squares. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.NineRegular
variable {K : Type} [Field K]

/-- The inverse affine change on all frequencies, with the gradient shift
already expressed over the field on which the support is being measured. -/
def originalFrequency (t z : Vec K (6+3)) : Vec K (6+3) :=
  Fin.append ((2:K) • front (n:=3) z) (back (m:=6) z) - t

def shiftedFrequency (t z : Vec K (6+3)) : Vec K (6+3) :=
  Fin.append ((2:K)⁻¹ • front (n:=3) (z+t)) (back (m:=6) (z+t))

theorem original_shifted [NeZero (2:K)] (t z : Vec K (6+3)) :
    originalFrequency t (shiftedFrequency t z)=z := by
  have f (v : Vec K 6) (l : Vec K 3) : front (Fin.append v l)=v := funext (Fin.append_left v l)
  have g (v : Vec K 6) (l : Vec K 3) : back (Fin.append v l)=l := funext (Fin.append_right v l)
  unfold shiftedFrequency originalFrequency
  rw [f,g,smul_smul,mul_inv_cancel₀ (NeZero.ne (2:K)),one_smul]
  have split (x : Vec K (6+3)) : Fin.append (front (n:=3) x) (back (m:=6) x)=x :=
    funext fun i ↦ Fin.addCases (fun j ↦ Fin.append_left ..) (fun j ↦ Fin.append_right ..) i
  rw [split,add_sub_cancel_right]

theorem shifted_original [NeZero (2:K)] (t z : Vec K (6+3)) :
    shiftedFrequency t (originalFrequency t z)=z := by
  have f (v : Vec K 6) (l : Vec K 3) : front (Fin.append v l)=v := funext (Fin.append_left v l)
  have g (v : Vec K 6) (l : Vec K 3) : back (Fin.append v l)=l := funext (Fin.append_right v l)
  unfold shiftedFrequency originalFrequency
  rw [sub_add_cancel,f,g,smul_smul,inv_mul_cancel₀ (NeZero.ne (2:K)),one_smul]
  exact funext fun i ↦ Fin.addCases (fun j ↦ Fin.append_left ..) (fun j ↦ Fin.append_right ..) i

/-- In original coordinates the support has uniformly bounded complexity
and the same codimension lower bound, for any gradient translation. -/
theorem physicalSupport (b : ℕ) : ∃ b', ∀ (K : Type) [Field K] [IsAlgClosed K] [NeZero (2:K)]
    (t : Vec K (6+3)) (S : Set (Vec K (6+3))) (j : ℕ), complexity S b → codimAtLeast S j →
    complexity (shiftedFrequency t ⁻¹' S) b' ∧ codimAtLeast (shiftedFrequency t ⁻¹' S) j := by
  obtain ⟨b',boundedImage⟩ := parametrizedImage_complexity (6+3) 0 (6+3) b 1
  refine ⟨b',?_⟩
  intro K _ _ _ t S j cx cod
  let d : Vec K (6+3) := Fin.append (fun _ : Fin 6 ↦ 2) (fun _ : Fin 3 ↦ 1)
  let P (i : Fin (6+3)) : Poly K ((6+3)+0) := C (d i)*X (i.castAdd 0)-C (t i)
  have defeq (z : Vec K (6+3)) (r : Vec K 0) :
      (fun i ↦ eval (Fin.append z r) (P i))=originalFrequency t z := by
    funext i
    cases i using Fin.addCases with
    | left j => simp [P,d,originalFrequency,front,-Fin.castAdd_zero]
    | right j => simp [P,d,originalFrequency,back,-Fin.natAdd_eq_addNat,-Fin.castAdd_zero]
  have same : shiftedFrequency t ⁻¹' S=parametrizedImage S P := by
    ext z
    constructor
    · intro hz
      exact ⟨shiftedFrequency t z,hz,0,(defeq _ 0).trans (original_shifted t z)⟩
    · rintro ⟨v,hv,r,h⟩
      rw [defeq] at h
      rwa [←h,Set.mem_preimage,shifted_original]
  rw [same]
  refine ⟨boundedImage K S P cx (fun i ↦ (totalDegree_sub ..).trans (max_le
    ((totalDegree_mul ..).trans (by simp)) (by simp))),?_⟩
  rcases cod with empty|⟨cap,dim⟩
  · exact Or.inl (by rw [←same,empty,Set.preimage_empty])
  · exact Or.inr ⟨cap,(parametrizedImage_dimension S P).trans (by simpa using dim)⟩

variable {k : Type} [Field k]

/-- The translated frequency in the original field commutes with passage
to the algebraic closure, on each actual displacement and pair of scalars. -/
theorem geometricFrequency [NeZero (2:k)] (F : Poly k (6+3)) (h w : Vec k (6+3)) (σ ρ : k) :
    let η := algebraMap k (Alg k)
    let t := (σ*ρ*(1-ρ)) • gradientAt F h
    extendVec η (frequencyEquiv F h σ ρ w)=shiftedFrequency (extendVec η t) (extendVec η w) := by
  intro η t
  rw [frequencyEquiv_apply]
  funext i
  cases i using Fin.addCases with
  | left j => simp [shiftedFrequency,extendVec,front,t,η,map_ofNat]
  | right j => simp [shiftedFrequency,extendVec,back,t,-Fin.natAdd_eq_addNat]

end DimensionGrowth.NineRegular
