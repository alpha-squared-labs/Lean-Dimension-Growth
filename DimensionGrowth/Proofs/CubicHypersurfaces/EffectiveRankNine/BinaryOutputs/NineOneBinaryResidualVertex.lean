/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryFullVertexHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinaryActiveVertexHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySilentVertexHessian
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricNonDescendedCommonSpace
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! In the residual nine-variable binary-output branch, the five-dimensional
ground section vertex actually has transverse rank at most three. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem oneBinaryOutput_corankOneVertex_fullHessian {k : Type} [Field k] [Infinite k] [NeZero (2:k)]
    {n r : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {A E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H)
    (dim : finrank k E+3=finrank k H) (vertex : normalFlag F A E H r) (line : finrank k A=1) :
    ∃ y : Vec k n,n≤(hessian F y).rank := by
  obtain ⟨a,na⟩ := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=A)).mp (by omega)
  by_cases active : ∃ x∈H,hessian F x *ᵥ a.val≠0
  · exact oneBinaryOutput_activeVertexLine_fullHessian hom binary dim vertex line a.val a.property active
  exact oneBinaryOutput_silentVertexLine_fullHessian hom full binary dim vertex line a.val a.property
    (fun z ↦ na (Subtype.ext z)) (fun x hx ↦ not_ne_iff.mp (fun nz ↦ active ⟨x,hx,nz⟩))

theorem quadricOneBinary_nine_residualVertexFlag {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) (full : effective F=9)
    {H : Submodule k (Vec k 9)} {A E S : Submodule (Alg k) (Vec (Alg k) 9)} {R : ℕ}
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (width : finrank (Alg k) S+3=9)
    (one : oneBinaryOutput (geometric F) E S (baseSpace H)) (residual : ∀ y,(hessian (geometric F) y).rank<9) :
    ∃ (D : Submodule k (Vec k 9)) (A' : Submodule (Alg k) (Vec (Alg k) 9)) (r : ℕ),
      normalFlag F D (sectionVertexSpace F H) H r ∧ normalFlag (geometric F) A' E (baseSpace H) r ∧
      r≤3 ∧ r≤R ∧ R≤r+2 := by
  obtain ⟨ve,len⟩ := oneBinaryOutput_sectionVertex_of_odd (hom.map _) one
  change sectionVertexSpace (geometric F) (baseSpace H)=E at ve
  have base := (sectionVertex_baseChange_of_odd F hom H).trans ve
  have wg : finrank k (sectionVertexSpace F H)+1=finrank (Alg k) S := by rwa [←base,baseSpace_finrank] at len
  obtain ⟨D,A',r,ground,geo,lo,hi⟩ := normalFlag_groundHyperplaneRestriction_withGeometric hom flag (base ▸ one.1) wg
  rw [base] at geo
  have de : finrank (Alg k) E=5 := by omega
  have dh : finrank (Alg k) E+3=finrank (Alg k) (baseSpace H) := by
    have w := flag.2.2.1
    omega
  have sz : finrank (Alg k) A'+r=finrank (Alg k) E := by obtain ⟨_,_,_,_,_,_,_,_,_,_,rk⟩ := geo; exact rk
  have ex (bad : ∃ y : Vec (Alg k) 9,9≤(hessian (geometric F) y).rank) : False := by
    obtain ⟨y,tag⟩ := bad
    exact (residual y).not_ge tag
  refine ⟨D,A',r,ground,geo,?_,lo,hi⟩
  by_contra! big
  by_cases top : r=finrank (Alg k) E
  · exact ex (oneBinaryOutput_nondegenerateVertex_fullHessian (hom.map _) one dh (by omega) (top ▸ geo))
  exact ex (oneBinaryOutput_corankOneVertex_fullHessian (hom.map _) ((effective_baseChange (E:=Alg k) F).trans full)
    one dh geo (by omega))

end DimensionGrowth
