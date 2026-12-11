/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperHenselianApproximation
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.FiniteAlgebraization.Existence

/-! The proper henselian finite étale equivalence, by approximation and Grothendieck existence. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 0A48.** Let `A` be a henselian local ring and `X` a proper scheme over
`A` with closed fibre `X₀ = X ×_{Spec A} Spec (A ⧸ 𝔪)`. Then base change
`FÉt_X ⥤ FÉt_{X₀}, U ↦ U ×_X X₀` is an equivalence of categories.

The three stages of the source's proof are composed by
`properHenselianFiniteEtaleEquivalence_of_adicFiniteAlgebraAlgebraization`; its one input,
Grothendieck existence for finite sheaves of algebras over a proper scheme over a complete local
Noetherian ring, is `adicFiniteAlgebraAlgebraization_of_isProper` (from Stacks 088C). -/
@[stacks 0A48,
  sga "1 X 2.1" "more general",
  sga "3 X 4.0" "more general",
  sga "3 XXIV 8.1.2" "more general",
  sga "4 XII 5.9",
  sga "4½ Arcata 4.2.1" "more general",
  sga "7 IX 2.2.4" "more general",
  sga "7 XIII 1.2.1" "more general"]
theorem isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing
    (A : Type u) [CommRing A] [HenselianLocalRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [IsProper f] :
    (finiteEtaleBaseChange (pullback.fst f
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal A)))))).IsEquivalence :=
  properHenselianFiniteEtaleEquivalence_of_adicFiniteAlgebraAlgebraization
    (fun R _ _ _ _ _ p hp => have := hp
      adicFiniteAlgebraAlgebraization_of_isProper R (IsLocalRing.maximalIdeal R) p)
    A f inferInstance

/-- Tag 0A48 (`isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing`) in the
shape `ProperHenselianFiniteEtaleEquivalence` consumed by the fundamental-group results. -/
@[ega "IV 18.5.15" "local Henselian case",
  sga "3 X 4.0" "more general",
  sga "7 IX 2.2.4" "more general"]
theorem properHenselianFiniteEtaleEquivalence : ProperHenselianFiniteEtaleEquivalence.{u} :=
  fun R _ _ _ p hp => have := hp
    isEquivalence_finiteEtaleBaseChange_of_isProper_of_henselianLocalRing R p

end AlgebraicGeometry
