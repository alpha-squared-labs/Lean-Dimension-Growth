/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilNormalCrossingsStrata
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilModifiedCoverClosure

/-! The reduced irreducible components of the actual boundary in the
projective modification. Their multiple intersections are proper by
construction, so only their relative smoothness enters Weil I (8.10). -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S T : Scheme.{0}}

/-- The reduced scheme structure on each irreducible component of the
closed complement of an open. -/
abbrev boundaryIndex (U : T.Opens) := ↥(irreducibleComponents (U.compl : Set T))

def reducedBoundaryComponent (U : T.Opens) (i : boundaryIndex U) : T.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨Subtype.val '' i.val, U.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ i.property)⟩

def boundaryComponentList (U : T.Opens) [NoetherianSpace T] : List (boundaryIndex U) := by
  classical
  letI : Fintype (boundaryIndex U) := NoetherianSpace.finite_irreducibleComponents.fintype
  exact Finset.univ.toList

private theorem memComponents (U : T.Opens) [NoetherianSpace T] (i : boundaryIndex U) :
    i ∈ boundaryComponentList U := by classical simp [boundaryComponentList]

private theorem memComplement {ι : Type} (B : ι → T.IdealSheafData) (l : List ι) (x : T) :
    x ∈ boundaryComplement B l ↔ ∀ i ∈ l, x ∉ (B i).support := by
  induction l with
  | nil => simp [boundaryComplement]
  | cons i l ih =>
    change (x ∉ (B i).support ∧ x ∈ boundaryComplement B l) ↔ _
    simp [ih]

/-- The complement of the finite list of canonical reduced components is
precisely the initial open. -/
theorem boundaryComponents_complement (U : T.Opens) [NoetherianSpace T] :
    boundaryComplement (reducedBoundaryComponent U) (boundaryComponentList U) = U := by
  ext x
  change x ∈ boundaryComplement _ _ ↔ x ∈ U
  rw [memComplement]
  constructor
  · intro avoids
    by_contra h
    let y : (U.compl : Set T) := ⟨x,h⟩
    let i : boundaryIndex U := ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
    exact avoids i (memComponents U i) ⟨y,mem_irreducibleComponent,rfl⟩
  · rintro hx i _ ⟨y,_,rfl⟩
    exact y.property hx

/-- Relative smoothness on the ambient scheme and every scheme-theoretic
multiple intersection of the specified closed components. -/
def smoothIntersections {ι : Type} (B : ι → T.IdealSheafData) (f : T ⟶ S) :
    List ι → {X : Scheme.{0}} → (X ⟶ T) → Prop
  | [], _, g => Smooth (g ≫ f)
  | i :: l, _, g => smoothIntersections B f l g ∧
      smoothIntersections B f l (pullback.snd (B i).subschemeι g ≫ g)

private theorem properIntersections {ι : Type} (B : ι → T.IdealSheafData) (f : T ⟶ S) (l : List ι)
    {X : Scheme.{0}} (g : X ⟶ T) [IsProper (g ≫ f)] (smooth : smoothIntersections B f l g) :
    smoothProperIntersections B f l g := by
  induction l generalizing X with
  | nil => exact ⟨smooth,inferInstance⟩
  | cons i l ih =>
    let p := pullback.snd (B i).subschemeι g
    have : IsProper p := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsProper (B i).subschemeι))
    have : IsProper ((p ≫ g) ≫ f) := by rw [Category.assoc]; infer_instance
    exact ⟨ih g smooth.1,ih (p ≫ g) smooth.2⟩

variable {Y : Scheme.{0}} {p : Y ⟶ S} [IsNoetherian S]

private instance noetherianCompactification (M : CompactificationOf (Over.mk p)) : IsNoetherian M.space where
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace M.toBase
  toIsLocallyNoetherian := @LocallyOfFiniteType.isLocallyNoetherian _ _ M.toBase M.property.2.toLocallyOfFiniteType IsNoetherian.toIsLocallyNoetherian

/-- Smoothness of the canonical boundary intersections on a given proper
model gives the required stratification of its original interior. -/
theorem strataOfReducedBoundary (M : CompactificationOf (Over.mk p))
    (smooth : smoothIntersections (reducedBoundaryComponent M.immersion.opensRange) M.toBase
      (boundaryComponentList M.immersion.opensRange) (𝟙 M.space)) : SmoothProperStrata S p := by
  let U := M.immersion.opensRange
  let B := reducedBoundaryComponent U
  let l := boundaryComponentList U
  have eq : boundaryComplement B l = U := boundaryComponents_complement U
  have rangeEq : Set.range M.immersion = Set.range (boundaryComplement B l).ι := by
    rw [Scheme.Opens.range_ι,eq]; rfl
  apply strataOfBoundaryCompactification B M.toBase l (properIntersections B M.toBase l _ smooth)
    p (IsOpenImmersion.isoOfRangeEq _ _ rangeEq)
  rw [IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
  exact Over.w M.obj.hom

/-- The smoothness required of the ambient compactification already holds
throughout its original open interior. -/
theorem universalCoverSmooth (k : Type) [Field k] [Fintype k] (m b : ℕ) :
    Smooth (universalOpenCoverFamily k m b) := by
  let R := CoeffRing k (m+1) (b+1)
  let T := Poly R (m+1)
  let π := Spec.algebraMap R T
  let u := (parameterOpen k m b).ι
  let e := Stacks.ArtinSchreier.coverHom k T (universalPhase k (m+1) (b+1))
  have : Smooth π := HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (inferInstanceAs (Algebra.Smooth R T)))
  have : Etale (pullback.snd e (pullback.fst π u)) := MorphismProperty.pullback_snd _ _ (inferInstanceAs (Etale e))
  have : Smooth (pullback.snd π u) := MorphismProperty.pullback_snd _ _ (inferInstanceAs (Smooth π))
  exact inferInstanceAs (Smooth (pullback.snd e (pullback.fst π u) ≫ pullback.snd π u))

theorem modifiedInteriorSmooth (k : Type) [Field k] [Fintype k] (m b : ℕ) :
    let M := universalModifiedCompactification k m b
    Smooth (M.immersion.opensRange.ι ≫ M.toBase) := by
  intro M
  have ht : M.immersion ≫ M.toBase = universalOpenCoverFamily k m b := Over.w M.obj.hom
  rw [← M.immersion.isoOpensRange_inv_comp,Category.assoc,ht]
  have := universalCoverSmooth k m b
  infer_instance

/-- The remaining concrete geometric assertion at (8.10) for the fixed
modified projective closure over the smooth coefficient open. -/
def universalBoundarySmooth (k : Type) [Field k] [Fintype k] (m b : ℕ) : Prop :=
  let M := universalModifiedCompactification k m b
  smoothIntersections (reducedBoundaryComponent M.immersion.opensRange) M.toBase
    (boundaryComponentList M.immersion.opensRange) (𝟙 M.space)

theorem residueFamilyLisse_of_universalBoundarySmooth (k : Type) [Field k] [Fintype k] (m b ℓ : ℕ)
    [Fact ℓ.Prime] (aux : ℓ ≠ ringChar k) (smooth : universalBoundarySmooth k m b)
    (θ : AddChar k ℚ_[ℓ]) : residueFamilyLisse k m b ℓ θ :=
  residueFamilyLisse_of_coverStrata k m b ℓ aux (strataOfReducedBoundary (universalModifiedCompactification k m b) smooth) θ

theorem smoothLeadingFormSum_of_universalBoundarySmooth
    (smooth : ∀ (k : Type) [Field k] [Fintype k] (m b : ℕ),
      2 ≤ m+1 → 3 ≤ b+1 → (b+1).Coprime (ringChar k) → universalBoundarySmooth k m b) :
    Claim.smoothLeadingFormSum :=
  smoothLeadingFormSum_of_coverStrata fun k _ _ m b hm hb cop ↦
    strataOfReducedBoundary (universalModifiedCompactification k m b) (smooth k m b hm hb cop)

end DimensionGrowth.WeilDeformation
