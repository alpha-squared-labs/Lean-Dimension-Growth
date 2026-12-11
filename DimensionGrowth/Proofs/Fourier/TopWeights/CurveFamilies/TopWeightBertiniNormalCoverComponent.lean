/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniSystemBaseChange
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveNormalization
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

/-! On a normal geometric finite étale cover select one clopen integral
component for Bertini, keeping coordinates in a prescribed finite subfield. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.Bertini
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private theorem surjective_of_nonemptyFiniteEtale {Y X : Scheme.{0}} [IrreducibleSpace X] [Nonempty Y]
    (q : Y ⟶ X) [IsFinite q] [Etale q] : Surjective q := by
  have h := Etale.iff_flat_and_formallyUnramified.mp ‹Etale q›
  have : Flat q := h.1
  have : LocallyOfFinitePresentation q := h.2.2
  have : UniversallyOpen q := UniversallyOpen.of_flat q
  have : PreconnectedSpace X := (IrreducibleSpace.connectedSpace X).toPreconnectedSpace
  have cl : IsClopen (Set.range q) := ⟨q.isClosedMap.isClosed_range,q.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (cl.eq_univ (Set.range_nonempty q))⟩

private theorem normal_exists_clopenIrreducibleComponent (Y : Scheme.{0})
    [IsNormal Y] [IsLocallyNoetherian Y] [Nonempty Y] :
    ∃ U : Y.Opens, IsClosed (U : Set Y) ∧ (U : Set Y) ∈ irreducibleComponents Y := by
  classical
  obtain ⟨ι,Z,_,integral,⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct_integral_normal Y).mp inferInstance
  let h : Y ≃ₜ (Σ i, Z i) := e.hom.homeomorph.trans (sigmaMk Z).symm
  let i : ι := (h (Classical.arbitrary Y)).1
  have : IsIntegral (Z i) := integral i
  let T := h ⁻¹' Set.range (Sigma.mk i)
  have hT : IsClopen T := isClopen_range_sigmaMk.preimage h.continuous
  let includeZ := @Sigma.mk ι (fun t ↦ ↥(Z t)) i
  have hr : IsIrreducible (Set.range includeZ) := by
    simpa only [Set.image_univ] using (IrreducibleSpace.isIrreducible_univ (Z i)).image includeZ continuous_sigmaMk.continuousOn
  have hI : IsIrreducible T := by
    simpa only [T,← h.image_symm] using hr.image h.symm h.symm.continuous.continuousOn
  refine ⟨⟨T,hT.isOpen⟩,hT.isClosed,hI,fun W hW hTW ↦ ?_⟩
  refine (disjoint_or_subset_of_isClopen hW.isConnected.isPreconnected hT).resolve_left ?_
  obtain ⟨z,hz⟩ := hI.nonempty
  exact fun disj ↦ Set.disjoint_left.mp disj (hTW hz) hz

/-- A connected locally Noetherian normal cover has one irreducible component. -/
theorem irreducible_normalConnectedCover (Y : Scheme.{0}) [IsNormal Y] [IsLocallyNoetherian Y]
    [ConnectedSpace Y] : IrreducibleSpace Y := by
  have : Nonempty Y := ‹ConnectedSpace Y›.toNonempty
  obtain ⟨U,closed,comp⟩ := normal_exists_clopenIrreducibleComponent Y
  have full : (U : Set Y) = Set.univ :=
    (show IsClopen (U : Set Y) from ⟨closed,U.isOpen⟩).eq_univ comp.1.nonempty
  exact { toNonempty := inferInstance, isPreirreducible_univ := full ▸ comp.1.isPreirreducible }

/-- The geometric total space of a finite étale cover can have several
components. Select a component and a finite-subfield section whose
inverse image in that component is irreducible. -/
theorem normalCover_bertini_section_inComponent_units (D : FamilyDivisors.{0,0}) (h : D.Hypotheses)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra D.k Ω] [Algebra.IsAlgebraic D.k Ω]
    {Y : Scheme.{0}} [IsNormal Y] [IsLocallyNoetherian Y] [Nonempty Y]
    (g : Y ⟶ (D.baseChangeFamily Ω).X) [IsFinite g] [Etale g] :
    let A := D.baseChangeFamily Ω
    ∃ Z : irreducibleComponents Y, ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (j : K →+* Ω),
      N < Nat.card K → ∃ a : Fin (Module.finrank A.k A.V) → K,
        (∀ i, a i ≠ 0) ∧ IsIrreducible (g ⁻¹' A.divisorSet (∑ i, (show A.k from j (a i)) • A.basis i) ∩ Z.val) := by
  let A := D.baseChangeFamily Ω
  let hA := bertiniHypotheses_algebraicBaseChange D h Ω
  have : GeometricallyIrreducible A.toBase := hA.geometricallyIrreducible
  have : IrreducibleSpace A.X := GeometricallyIrreducible.irreducibleSpace_of_subsingleton A.toBase
  obtain ⟨U,closed,comp⟩ := normal_exists_clopenIrreducibleComponent Y
  let q : U.toScheme ⟶ A.X := U.ι ≫ g
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _ (by rwa [Scheme.Opens.range_ι])
  have : IsFinite q := inferInstanceAs (IsFinite (U.ι ≫ g))
  have : Etale q := inferInstanceAs (Etale (U.ι ≫ g))
  have : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace comp.1
  have : Nonempty U.toScheme := comp.1.nonempty.to_subtype
  have : Surjective q := surjective_of_nonemptyFiniteEtale q
  have geom := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed Ω U.toScheme (q ≫ A.toBase)
  obtain ⟨N,good⟩ := geometricCover_bertini_irreducibleSection_overLargeSubfield_units D h Ω q geom
  refine ⟨⟨U,comp⟩,N,fun K _ _ j card ↦ ?_⟩
  obtain ⟨a,nonzero,ha⟩ := good K j card
  refine ⟨a,nonzero,?_⟩
  have im := ha.image U.ι U.ι.continuous.continuousOn
  change IsIrreducible (U.ι '' (U.ι ⁻¹' (g ⁻¹' A.divisorSet _))) at im
  rwa [Set.image_preimage_eq_inter_range,Scheme.Opens.range_ι] at im

theorem normalCover_bertini_section_inComponent (D : FamilyDivisors.{0,0}) (h : D.Hypotheses)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra D.k Ω] [Algebra.IsAlgebraic D.k Ω]
    {Y : Scheme.{0}} [IsNormal Y] [IsLocallyNoetherian Y] [Nonempty Y]
    (g : Y ⟶ (D.baseChangeFamily Ω).X) [IsFinite g] [Etale g] :
    let A := D.baseChangeFamily Ω
    ∃ Z : irreducibleComponents Y, ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (j : K →+* Ω),
      N < Nat.card K → ∃ a : Fin (Module.finrank A.k A.V) → K,
        IsIrreducible (g ⁻¹' A.divisorSet (∑ i, (show A.k from j (a i)) • A.basis i) ∩ Z.val) := by
  obtain ⟨Z,N,good⟩ := normalCover_bertini_section_inComponent_units D h Ω g
  refine ⟨Z,N,fun K _ _ j large ↦ ?_⟩
  obtain ⟨a,_,irr⟩ := good K j large
  exact ⟨a,irr⟩

end DimensionGrowth
