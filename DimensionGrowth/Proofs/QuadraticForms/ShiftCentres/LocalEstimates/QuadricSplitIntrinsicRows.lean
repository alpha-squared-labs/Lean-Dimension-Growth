/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitPairPullback
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitMarkedRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.RestrictedHessianRankExtension
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexReductionMatrix
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! The full local nonopposite row in the split marked case of the quadric-span count in effective
rank at least ten, derived from the two original geometric marks over the residue field. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem frame_inverse_pullback {k : Type} [Field k] {n : ℕ}
    (L : Vec k n ≃ₗ[k] Vec k n) (F : Poly k n) :
    F = linearPullback L.toLinearMap (linearPullback L.symm.toLinearMap F) := by
  rw [←linearPullback_comp_apply,
    show L.symm.toLinearMap.comp L.toLinearMap=LinearMap.id from LinearMap.ext L.symm_apply_apply]
  have axis (i : Fin n) : linearPullback (LinearMap.id : Vec k n →ₗ[k] _) (X i)=X i := by
    simp [linearPullback,linForm,LinearMap.toMatrix'_apply,Pi.single_apply,ite_mul]
  induction F using MvPolynomial.induction_on with
  | C a => simp [linearPullback]
  | add f g hf hg => rw [map_add,←hf,←hg]
  | mul_X f i hf => rw [map_mul,←hf,axis]

private theorem groundHessian_mem_radical {k : Type} [Field k] [NeZero (2:Alg k)] {n R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A H : Submodule (Alg k) (Vec (Alg k) n)}
    {S : Submodule k (Vec k n)} (flag : normalFlag (geometric F) A (baseSpace S) H R)
    {v : Vec k n} (vs : v∈S) (ann : ∀ x∈S, hessian F v *ᵥ x=0) :
    extendVec (algebraMap k (Alg k)) v ∈ A := by
  let ι := algebraMap k (Alg k)
  let V := extendVec ι v
  apply (quadricNormalFlag_radicalCriterion (hom.map _) flag V).mpr
  refine ⟨Submodule.subset_span ⟨v,vs,rfl⟩,?_⟩
  let M := hessian (geometric F) V
  have eq : M=(hessian F v).map ι := Matrix.ext (hessianSamples_map ι F v)
  have all : baseSpace S ≤ M.mulVecLin.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change M *ᵥ (ι ∘ x)=0
    rw [eq]
    exact funext fun i ↦ (ι.map_mulVec _ _ _).symm.trans ((congrArg ι (congrFun (ann x hx) i)).trans ι.map_zero)
  exact fun x hx ↦ all hx

theorem quadricSplitIntrinsic_markedRows :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k 10), F.IsHomogeneous 3 → effective F=10 →
      ∀ (H : Submodule k (Vec k 10)) (A S : Submodule (Alg k) (Vec (Alg k) 10)),
      normalFlag (geometric F) A S (baseSpace H) 4 → finrank (Alg k) S+3=10 →
      ∀ pair : SplitQuadricEndpointPair (geometric F) A S (baseSpace H) 4,
      let O := quadricMarkedEndpointOpen (geometric F) A S (baseSpace H) 4 (some pair)
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (10+10) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 10 b := by
  classical
  obtain ⟨b,row⟩ := QuadricRegularFactor.split_marked_original_rows 10
  refine ⟨b,?_⟩
  intro k _ _ _ _ _ size F hom full H A S flag width pair O ψ nt
  let ι := algebraMap k (Alg k)
  let U := planeFieldPoints k S
  have desc : baseSpace U=S := pair.span_descends hom full flag width
  have nf : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 4 := desc ▸ flag
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom nf
  have wu : finrank k U=7 := by have := baseSpace_finrank U; rw [desc] at this;omega
  obtain ⟨E,M,B,C,sym,rank,bh,_,span,hyper,model,_,radical⟩ :=
    normalFlag_quadricBlockFrame_radical (N:=7) hom ground wu
  let L := E.trans (splitEndpointCoordinates k 7 3).symm
  let J := L.symm
  let P := (J.toLinearMap.toMatrix'.map ι).mulVecLin
  let Q := (L.toLinearMap.toMatrix'.map ι).mulVecLin
  let G := linearPullback J.toLinearMap F
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have eff : effective G=10 := le_antisymm (effective_le_variables G) (full.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have inv (x : Vec k 7) (t : Vec k 3) : J (Fin.append x t)=E.symm (x,t) := by
    change E.symm ((splitEndpointCoordinates k 7 3) ((splitEndpointCoordinates k 7 3).symm (x,t)))=_
    rw [LinearEquiv.apply_symm_apply]
  have std (x t) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun u ↦ eval u C) x t := by
    rw [show G=_ from rfl,eval_linearPullback,show J.toLinearMap _=E.symm (x,t) from inv x t,model]
  let H₀ := coordinateHyperplane k ((0:Fin 3).natAdd 7)
  have pullH : H₀.comap L.toLinearMap=H := by
    ext v
    change (Fin.append (E v).1 (E v).2) ((0:Fin 3).natAdd 7)=0 ↔ _
    rw [Fin.append_right]
    exact (hyper v).symm
  have stdH : H.comap J.toLinearMap=H₀ := by
    ext x
    change J x∈H ↔ x∈H₀
    rw [←pullH]
    change L (L.symm x)∈H₀ ↔ x∈H₀
    rw [L.apply_symm_apply]
  have transported := pair.changeFrame J
  dsimp only at transported
  change ∃ q : SplitQuadricEndpointPair (geometric G) (A.comap P) (S.comap P) (baseSpace (H.comap J.toLinearMap)) 4,
    quadricMarkedEndpointOpen (geometric G) (A.comap P) (S.comap P) (baseSpace (H.comap J.toLinearMap)) 4 (some q)=P ⁻¹' O at transported
  rw [stdH] at transported
  obtain ⟨q,openEq⟩ := transported
  have hq : baseSpace H₀=(baseSpace H).comap P := stdH ▸ baseSpace_quotientComap J.toLinearMap J.surjective H
  have inside : S.comap P≤baseSpace H₀ := hq ▸ Submodule.comap_mono flag.2.1
  have tang (x : Vec k 7) : extendVec ι (Fin.append x (0:Vec k 3))∈S.comap P := by
    change P (extendVec ι _)∈S
    rw [show P (extendVec ι _)=_ from geometricQuotient_extendVec J.toLinearMap _,show J.toLinearMap _=E.symm (x,0) from inv x 0,←desc]
    exact Submodule.subset_span ⟨_,(span _).mpr (by simp),rfl⟩
  have rad (c : Vec k 7) (z : M *ᵥ c=0) : extendVec ι (Fin.append c (0:Vec k 3))∈A.comap P := by
    change P (extendVec ι _)∈A
    rw [show P (extendVec ι _)=_ from geometricQuotient_extendVec J.toLinearMap _,show J.toLinearMap _=E.symm (c,0) from inv c 0]
    exact groundHessian_mem_radical hom nf ((span _).mpr (by simp)) (radical c z)
  let O₀ := quadricMarkedEndpointOpen (geometric G) (A.comap P) (S.comap P) (baseSpace H₀) 4 (some q)
  have openMap : O₀=P ⁻¹' O := openEq
  have table := (row k size G (homogeneous_linearPullback _ hom) eff M sym rank B bh _ std (A.comap P)
    (S.comap P) inside tang rad q L.toLinearMap L.surjective).2 ψ nt
  have masks : {x : Vec k 10 | geomGrid (Q ⁻¹' O₀) x}={x | geomGrid O x} := by
    ext x
    change Q (extendVec ι x)∈O₀ ↔ _
    rw [openMap]
    change P (Q (extendVec ι x))∈O ↔ extendVec ι x∈O
    have forward : Q (extendVec ι x)=extendVec ι (L x) := geometricQuotient_extendVec L.toLinearMap x
    have inverse : P (extendVec ι (L x))=extendVec ι (J (L x)) := geometricQuotient_extendVec J.toLinearMap (L x)
    rw [forward,inverse,show J (L x)=x from L.symm_apply_apply x]
  rw [show (coordinateHyperplane k ((0:Fin 3).natAdd 7)).comap L.toLinearMap=H from pullH,←eq] at table
  exact masks ▸ table

end DimensionGrowth
