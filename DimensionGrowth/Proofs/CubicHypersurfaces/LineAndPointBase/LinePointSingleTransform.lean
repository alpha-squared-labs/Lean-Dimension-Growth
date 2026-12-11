/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointEndpointOpen
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPlaneCharacter
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! The single transform for the small-nonzero-fibre case of `Claim.lineAndIsolatedPoints`. The zero
level is measured on the actual normal open. `Claim.fourNormalSingle` then controls the
original transform, with one support valid for every nontrivial character. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint

/-- Every scalar slice has dimension at most one, including the surviving
part of the zero fibre. -/
theorem singleIncidence {k : Type} [Field k] {n f b : ℕ} (E : Endpoint k n f 4)
    (ind : LinearIndependent (Alg k) E.H) (U : Submodule (Alg k) (Vec (Alg k) 4))
    (fin : ((endpointNormalForms E ind).base \ linearPoints U).Finite)
    (small : ∀ y≠0,affineDim ((endpointNormalForms E ind).fiber y)≤1)
    (out : ∀ u∈E.normalOpen,u∉U) (mask : complexity E.openSet b) (v : Vec (Alg k) f) :
    dimAtMost (singleEndpointIncidence E v) 2 := by
  apply singleEndpointIncidence_retainedFibres E ind (fun y ↦ ?_) mask v
  by_cases zero : y=0
  · subst y
    apply dimAtMost_subset _ (retainedZeroDimension (endpointNormalForms E ind) U fin)
    exact fun u hu ↦ ⟨out u hu.1,hu.2⟩
  · exact dimAtMost_subset (fun _ hu ↦ hu.2) (dimAtMost_of_affineDim_le _ (small y zero))

/-- The single-endpoint transform for four normal variables on the original residue field. The
endpoint, the frequency support and the uniform constants are independent of the character. -/
theorem maskedTransform (diagonal : Claim.fourNormalSingle) (f : ℕ) (hf : 1≤f) :
    let n := f+4
    ∃ (C : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),p₀<ringChar k →
      F.IsHomogeneous 3 → singularCodim F 3 → geomNormal F 4 f (fun M ↦ lineAndPoints M.base ∧
        ∀ y≠0,affineDim (M.fiber y)≤1) →
      ∃ (A : Endpoint k n f 4) (U : Submodule (Alg k) (Vec (Alg k) 4)) (S : Set (Vec (Alg k) n)),
        A.F=F ∧ complexity A.openSet b ∧ complexity A.normalOpen b ∧ complexity A.openSetᶜ b ∧
        codimAtLeast A.openSetᶜ 2 ∧ (∀ u∈A.normalOpen,u∉U) ∧
        (∃ ind : LinearIndependent (Alg k) A.H,let M := endpointNormalForms A ind
          finrank (Alg k) U=2 ∧ linearPoints U⊆M.base ∧ (M.base \ linearPoints U).Finite ∧
          (M.base \ linearPoints U).Nonempty ∧ ∀ y≠0,affineDim (M.fiber y)≤1) ∧
        complexity S b ∧ codimAtLeast S (f-4) ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ l,
          ‖singleFT ψ (centered F {x | geomGrid A.openSet x}) l‖≤C*residueSize k^(f+1) ∧
          (¬geomGrid S l → singleFT ψ (centered F {x | geomGrid A.openSet x}) l=0) := by
  classical
  intro n
  obtain ⟨d,mask⟩ := conjugateEndpoint n f
  obtain ⟨C,p₀,b,transform⟩ := diagonal f d
  let deleted := n+(3*2^n)*(n+(n+1)+1)
  refine ⟨C,4+d+deleted+b,max 2 p₀,?_⟩
  rintro k _ _ F char hom cod ⟨M,⟨L,sur,values⟩,shape,small⟩
  obtain ⟨U,two,line,fin,points⟩ := shape
  let K := Alg k
  let φ := algebraMap k K
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  have same : finrank K (Vec K n)=finrank K (Vec K f × Vec K 4) := by simp [n,finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mpr sur,sur⟩
  obtain ⟨A,eqF,_,eqH,eqG,cx,normal,out,cd,comp,planes,_,union,_⟩ :=
    mask k F M e U hf cod values two line fin
  have li : LinearIndependent K A.H := eqH ▸ M.independent
  have sameM : endpointNormalForms A li=M := by cases M; simp_all [endpointNormalForms]
  let χ := AddChar.FiniteField.primitiveChar_to_Complex k
  have nt : χ≠1 := by simpa only [AddChar.mulShift_one] using
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k (a:=1) one_ne_zero)
  obtain ⟨S,sb,sc,estimate⟩ := transform k (by omega) A χ nt cx
    (singleIncidence A li U (sameM ▸ fin) (sameM ▸ small) out cx)
  let g := centered F {x | geomGrid A.openSet x}
  refine ⟨A,U,S,eqF,cx.enlarge (by omega),normal.enlarge (by omega),comp.enlarge (by change deleted≤_; omega),
    cd,out,⟨li,sameM ▸ ⟨two,line,fin,points,small⟩⟩,sb.enlarge (by omega),sc,?_⟩
  intro ψ nontrivial l
  change ‖singleFT ψ g l‖≤_ ∧ (_ → singleFT ψ g l=0)
  rw [planeComplement_singleFT F hom A.openSet planes union χ ψ nt nontrivial l]
  simpa only [singleEndpoint_original_eq_centeredFT A χ nt,eqF] using estimate l

end DimensionGrowth.LinePoint
