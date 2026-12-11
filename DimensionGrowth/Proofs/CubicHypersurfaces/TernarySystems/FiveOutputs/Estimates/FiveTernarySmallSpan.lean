/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalSpan
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpointCodimension
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpointCodimension
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpans
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates

/-! If a two-dimensional fibre has a top component whose coefficient
image spans fewer than three affine directions, its original parameter
(p,v) has codimension at least four. No preferred basis is required. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

private theorem topComponent_linearImage {n e : ℕ} {V C : Set (Vec k n)} (top : topComponent V C e)
    (E : Vec k n ≃ₗ[k] Vec k n) : topComponent (E '' V) (E '' C) e := by
  let L := E.symm.toLinearMap
  have pre : E '' C=L ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change E.symm (E x)∈C
      rwa [E.symm_apply_apply]
    · exact fun h ↦ ⟨L y,h,E.apply_symm_apply y⟩
  have prime := prime_linear_preimage (L:=L) (J:=E.toLinearMap) top.2.1 E.apply_symm_apply
    (Set.image_preimage_eq _ E.symm.surjective)
  have dim : affineDim (E '' C)=e := by
    rw [pre,affineDim_surjection_preimage L E.symm.surjective,show L.ker=⊥ from E.symm.ker]
    simp [top.2.2.1]
  refine ⟨pre ▸ closed_linear_preimage top.1 L,pre ▸ prime,dim,?_⟩
  rintro _ ⟨x,hx,rfl⟩ P vanish
  have pull : linearPullback E.toLinearMap P∈vanishingIdeal k V := fun y hy ↦
    (eval_linearPullback _ y P).trans (vanish _ ⟨y,hy,rfl⟩)
  exact (eval_linearPullback _ x P).symm.trans (top.2.2.2 hx _ pull)

/-- The precise joint exceptional locus for a three-dimensional affine
coefficient span. Its definition uses the untransformed two endpoints. -/
def fiveTernarySmallSpan (M : NormalForms k 3 5) : Set (Vec k (3+5)) :=
  {z | let V := twoEndpointFiber M (front z) (back z)
    affineDim V=2 ∧ ∃ C,topComponent V C 2 ∧ finrank k (outputDirections (fiveTernaryEndpointOutput M (front z)) C)<3}

private theorem fiveTernary_smallSpan_changeCoordinates (M Q : NormalForms k 3 5)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (T : Vec k 5 ≃ₗ[k] Vec k 5)
    (model : ∀ x,T (M.mapValue x)=Q.mapValue (S x)) :
    fiveTernarySmallSpan M ⊆ (endpointBlocks S T).toLinearMap ⁻¹' fiveTernarySmallSpan Q := by
  rintro z ⟨dim,C,top,small⟩
  let p : Vec k 3 := front z
  let v : Vec k 5 := back z
  let E := endpointBlocks S (LinearEquiv.refl k (Vec k 2))
  let J := endpointBlocks T S
  let D := fiveTernaryEndpointOutput M p
  let D' := fiveTernaryEndpointOutput Q (S p)
  have member (x) : E x∈twoEndpointFiber Q (S p) (T v) ↔ x∈twoEndpointFiber M p v := by
    simp only [twoEndpointFiber,Set.mem_ofPred_eq,E,blocks_front,blocks_back,LinearEquiv.refl_apply,
      ←map_add S,←model,←map_smul T,←map_add T,←map_neg T,T.map_ne_zero_iff,T.injective.eq_iff]
  have domain : E '' twoEndpointFiber M p v=twoEndpointFiber Q (S p) (T v) := by
    ext y
    obtain ⟨x,rfl⟩ := E.surjective y
    exact ⟨fun ⟨a,ha,eq⟩ ↦ (member x).mpr (E.injective eq ▸ ha),fun h ↦ ⟨x,(member x).mp h,rfl⟩⟩
  have value (x) : D' (E x)=J (D x) := by
    have send (a : Vec k 5) (b : Vec k 3) : J (Fin.append a b)=Fin.append (T a) (S b) := by
      apply (splitEndpointCoordinates k 5 3).injective
      change (front (J (Fin.append a b)),back (J (Fin.append a b)))=(front (Fin.append (T a) (S b)),back (Fin.append (T a) (S b)))
      rw [show front (J (Fin.append a b))=T (front (Fin.append a b)) from blocks_front T S _,
        show back (J (Fin.append a b))=S (back (Fin.append a b)) from blocks_back T S _]
      exact Prod.ext ((congrArg T (funext (Fin.append_left a b))).trans (funext (Fin.append_left _ _)).symm)
        ((congrArg S (funext (Fin.append_right a b))).trans (funext (Fin.append_right _ _)).symm)
    simp only [D,D',fiveTernaryEndpointOutput,E,blocks_front,blocks_back,LinearEquiv.refl_apply,
      send,map_smul,←map_add S,←model]
  have images : outputDirections D' (E '' C) ≤ (outputDirections D C).map J.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨D x-D y,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,(map_sub J ..).trans (by rw [value,value])⟩
  change affineDim (twoEndpointFiber Q (front (endpointBlocks S T z)) (back (endpointBlocks S T z)))=2 ∧
    ∃ C,topComponent (twoEndpointFiber Q (front (endpointBlocks S T z)) (back (endpointBlocks S T z))) C 2 ∧
      finrank k (outputDirections (fiveTernaryEndpointOutput Q (front (endpointBlocks S T z))) C)<3
  simp only [blocks_front,blocks_back]
  refine ⟨(fiveTernary_twoEndpoint_changeCoordinates M Q S T model p v).symm.trans dim,E '' C,domain ▸ topComponent_linearImage top E,?_⟩
  rw [show front (m:=3) (n:=5) (endpointBlocks S T z)=S p from blocks_front S T z]
  exact (Submodule.finrank_mono images).trans_lt ((Submodule.finrank_map_le ..).trans_lt small)

private theorem squareCentre_smallSpan_codimension [NeZero (2:k)] (M : NormalForms k 3 5)
    (model : ∀ x,M.mapValue x=ternarySquareCentreMap x) : codimAtLeast (fiveTernarySmallSpan M) 4 := by
  let A := {z : Vec k (3+5) | front z 0=0 ∧ front z 1=0 ∧ 2≤affineDim (twoEndpointFiber M (front z) (back z))}
  let B := {z : Vec k (3+5) | ∃ c : k,back z=c • M.mapValue (front z)}
  have dim : dimAtMost (A∪B) 4 := dimAtMost_union (fiveTernary_squareCentre_axisDimension M)
    (ternaryEndpoint_proportional_dimension M)
  have sub : fiveTernarySmallSpan M⊆A∪B := by
    rintro z ⟨high,C,top,small⟩
    let p : Vec k 3 := front z
    by_cases P : p 0≠0 ∨ p 1≠0
    · obtain ⟨μ,η,align⟩ := fiveTernary_squareCentre_alignment M model p (back z) P high.ge
      by_cases eq : η=p 2*μ
      · right
        refine ⟨μ,?_⟩
        change back z=μ • M.mapValue p
        rw [align,model,eq]
        funext i;fin_cases i <;> simp [ternarySquareCentreMap] <;> ring
      let δ := η-p 2*μ
      have nd : δ≠0 := sub_ne_zero.mpr eq
      have freq : back z=squareCentreFrequency p μ δ := by
        rw [align,squareCentreFrequency,show p 2*μ+δ=η from by dsimp [δ];ring]
      have mid : affineDim (twoEndpointFiber M p (squareCentreFrequency p μ δ))=2 := freq ▸ high
      have component : topComponent (twoEndpointFiber M p (squareCentreFrequency p μ δ)) C 2 := freq ▸ top
      exact False.elim ((Nat.not_le_of_lt small) (fiveTernary_exceptionalComponent_span M model p P μ δ nd C mid component))
    · push Not at P
      exact Or.inl ⟨P.1,P.2,high.ge⟩
  exact Or.inr ⟨by decide,(affineDim_mono sub).trans (affineDim_le_of_dimAtMost dim)⟩

/-- Every two-dimensional fibre outside a codimension-four subset of
the original eight parameters has affine coefficient span at least
three on every two-dimensional top component. -/
theorem fiveTernary_smallSpan_codimension [NeZero (2:k)] (M : NormalForms k 3 5) :
    codimAtLeast (fiveTernarySmallSpan M) 4 := by
  rcases M.base.eq_empty_or_nonempty with free|base
  · have sub : fiveTernarySmallSpan M⊆{z | 2≤affineDim (twoEndpointFiber M (front z) (back z))} :=
      fun _ h ↦ h.1.ge
    rcases fiveTernary_baseFree_codimension M (NeZero.ne _) free with empty|⟨j,dim⟩
    · exact Or.inl (Set.subset_empty_iff.mp (sub.trans_eq empty))
    · exact Or.inr ⟨j,(affineDim_mono sub).trans dim⟩
  obtain ⟨S,T,values⟩ := fiveTernary_basePoint_coordinates M base
  let Q := ternarySquareCentreNormalForms k
  have model (x) : T (M.mapValue x)=Q.mapValue (S x) := (values x).trans (ternarySquareCentreNormalForms_value _).symm
  have sub := fiveTernary_smallSpan_changeCoordinates M Q S T model
  rcases codimAtLeast_surjectivePreimage (endpointBlocks S T).toLinearMap (endpointBlocks S T).surjective
      (squareCentre_smallSpan_codimension Q ternarySquareCentreNormalForms_value) with empty|⟨j,dim⟩
  · exact Or.inl (Set.subset_empty_iff.mp (sub.trans_eq empty))
  · exact Or.inr ⟨j,(affineDim_mono sub).trans dim⟩

end DimensionGrowth
