/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalPlaneCoefficients
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFrequencyCut
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalFibre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport

/-! Two independent normal-frequency evaluations and the compatible
rank-six principal coordinates embed the admissible linear frequency
space into the nondegenerate six-dimensional dual quadratic space. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k]

@[expose] def denseFrequencySpace (V : Submodule k (Vec k 7)) (a b : Vec k 7) (s t : Vec k 2) : Submodule k (Vec k 9) :=
  freeRayFrequencySpace V s a true ⊓ freeRayFrequencySpace V t b true

@[expose] def principalRead (I : Fin 6 ↪ Fin 7) : Vec k 9 →ₗ[k] Vec k 6 :=
  LinearMap.funLeft k k (fun i ↦ (I i).castAdd 2)

@[expose] def denseFrequencyQuadric (I : Fin 6 ↪ Fin 7) (A : Mat k 6) : Poly k 9 :=
  linearPullback (principalRead I) (flagFrameQuadric A.adjugate)

theorem denseFrequencyQuadric_eval (I : Fin 6 ↪ Fin 7) (A : Mat k 6) (w : Vec k 9) :
    eval w (denseFrequencyQuadric I A)=quad A.adjugate ((front (m:=7) (n:=2) w) ∘ I) :=
  (eval_linearPullback ..).trans (flagFrameQuadric_eval ..)

theorem denseFrequency_dimension [Infinite k] [NeZero (2:k)] (V : Submodule k (Vec k 7)) (dim : finrank k V≤5)
    (A : Mat k 7) (sa : A.IsSymm) (rk : A.rank=6) (I : Fin 6 ↪ Fin 7) (nd : (A.submatrix I I).det≠0) (sub : V≤A.mulVecLin.range)
    (s t : Vec k 2) (apart : s 0*t 1-s 1*t 0≠0) (a b : Vec k 7) :
    let W := denseFrequencySpace V a b s t
    dimAtMost {w : Vec k 9 | w∈W ∧ eval w (denseFrequencyQuadric I (A.submatrix I I))=0} 4 := by
  intro W
  let H : Vec k 9 →ₗ[k] Vec k 7 := LinearMap.funLeft k k (Fin.castAdd 2)
  have cut (w) (ok : w∈W) : H w∈V ∧ dot (back (m:=7) (n:=2) w) s=dot a (H w)/2 ∧ dot (back (m:=7) (n:=2) w) t=dot b (H w)/2 := by
    obtain ⟨left,right⟩ := ok
    have e := (mem_freeRayFrequencySpace V s a true w).mp left
    have d := (mem_freeRayFrequencySpace V t b true w).mp right
    exact ⟨e.1,sub_eq_zero.mp (e.2 rfl),sub_eq_zero.mp (d.2 rfl)⟩
  have head (w) (ok : w∈W) (zero : H w=0) : w=0 := by
    obtain ⟨_,l,r⟩ := cut w ok
    let z := back (m:=7) (n:=2) w
    have dot₀ : dot z s=0 := by simpa [zero,dot] using l
    have dot₁ : dot z t=0 := by simpa [zero,dot] using r
    have annih (q : Vec k 2) : z ⬝ᵥ q=0 := by
      obtain ⟨c,d,eq⟩ := Pencil.parameterCoordinates s t apart q
      rw [eq,dotProduct_add,dotProduct_smul,dotProduct_smul,show z ⬝ᵥ s=0 from dot₀,show z ⬝ᵥ t=0 from dot₁];simp
    have tail : z=0 := funext fun i ↦ by simpa using annih (Pi.single i 1)
    calc
      w = Fin.append (H w) z := (Fin.append_castAdd_natAdd (m:=7) (n:=2) (f:=w)).symm
      _ = 0 := by rw [zero,tail];funext j;cases j using Fin.addCases (m:=7) (n:=2) <;> simp
  let h := (H.domRestrict W).codRestrict V (fun x ↦ (cut x x.property).1)
  have hi : Function.Injective h := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun x hx ↦ Subtype.ext (head x x.property (congrArg Subtype.val hx))))
  have size := (h.finrank_le_finrank_of_injective hi).trans dim
  let J := principalRead (k:=k) I
  let B := A.submatrix I I
  let L := J.domRestrict W
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    apply Subtype.ext
    change x.val=0
    apply head x x.property
    have compat := (principalCompatibility A I rk nd (H x)).mp (sub (cut x x.property).1)
    change H x ∘ I=0 at hx
    rw [hx,mulVec_zero,mulVec_zero] at compat
    exact (smul_eq_zero.mp compat).resolve_left nd
  by_cases small : finrank k W≤4
  · exact dimAtMost_of_affineDim_le _ ((affineDim_mono (show {w | w∈W ∧ eval w _=0}⊆(W:Set (Vec k 9)) from fun _ h ↦ h.1)).trans
      ((subspace_affineDim W).le.trans (by exact_mod_cast small)))
  apply affineFibre_properPolynomial {w | w∈W ∧ eval w (denseFrequencyQuadric I B)=0} 0 W size (fun w hw ↦ by simpa using hw.1) (denseFrequencyQuadric I B) (fun w hw ↦ hw.2)
  by_contra! van
  have iso (v : Vec k 6) (hv : v∈L.range) : quad B.adjugate v=0 := by
    obtain ⟨w,rfl⟩ := hv
    change quad B.adjugate (front (m:=7) (n:=2) w.val ∘ I)=0
    simpa only [zero_add,denseFrequencyQuadric_eval] using van w.val w.property
  have sym : B.adjugate.IsSymm := by change B.adjugateᵀ=B.adjugate;rw [adjugate_transpose,show Bᵀ=B from sa.submatrix I]
  have ker : B.adjugate.mulVecLin.ker=⊥ := LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rw [det_adjugate];exact pow_ne_zero _ nd))))
  have bound := isotropicSpace_radical_dimension B.adjugate sym L.range iso
  rw [ker,inf_bot_eq,finrank_bot] at bound
  have dims := (LinearEquiv.ofInjective L inj).finrank_eq
  omega

end DimensionGrowth.MovingRadical
