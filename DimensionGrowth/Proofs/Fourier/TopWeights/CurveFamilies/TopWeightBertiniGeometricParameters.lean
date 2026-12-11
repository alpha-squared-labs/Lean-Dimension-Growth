/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniFiniteParameters
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBertiniCoverSection
public import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.UniversallyInjective

/-! Specialization in a geometric Bertini open using finite-subfield
coordinates, and descent of irreducibility from one geometric component. -/
public noncomputable section
open AlgebraicGeometry Stacks.Bertini
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- An open condition over the ambient field can be imposed on coordinates
in any sufficiently large finite subfield, independently of the field of
definition of the equations cutting out the complement. -/
theorem bertiniOpen_geometricPoint_overLargeSubfield_units (D : FamilyDivisors.{0,0})
    (U : D.parameterBase.Opens) (nonempty : U.carrier.Nonempty) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (j : K →+* D.k), N < Nat.card K →
      ∃ a : Fin (Module.finrank D.k D.V) → K,
        (∀ i, a i ≠ 0) ∧ ∀ p : Spec (.of D.k), D.parameterPoint (j ∘ a) p ∈ U := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨f,hfU,hxf⟩ :=
    (isAffineOpen_top D.parameterBase).exists_basicOpen_le (V := U) ⟨x,hx⟩ trivial
  let F := D.parameterBaseΓEquiv.symm f
  have hfF : f = D.parameterBaseΓEquiv F := by simp [F]
  have hF : F ≠ 0 := by
    rintro h0
    rwa [hfF,h0,map_zero,Scheme.basicOpen_zero] at hxf
  let G := F * ∏ i : D.basisIndex, MvPolynomial.X i
  have hG : G ≠ 0 := mul_ne_zero hF (Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i)
  refine ⟨G.totalDegree,fun K _ _ j large ↦ ?_⟩
  let : Fintype K := Fintype.ofFinite K
  let T := Finset.univ.map (⟨j,j.injective⟩ : K ↪ D.k)
  have degree (i : D.basisIndex) : G.degreeOf i < T.card :=
    (G.degreeOf_le_totalDegree i).trans_lt (by simpa only [T,Finset.card_map,Finset.card_univ,Fintype.card_eq_nat_card] using large)
  obtain ⟨b,inside,nonzero⟩ : ∃ b : D.basisIndex → D.k, (∀ i, b i ∈ T) ∧ MvPolynomial.eval b G ≠ 0 := by
    by_contra! hall
    exact hG (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset G (fun _ ↦ T) degree hall)
  have preimage (i : D.basisIndex) : ∃ c : K, j c = b i := by
    obtain ⟨c,_,eq⟩ := Finset.mem_map.mp (inside i)
    exact ⟨c,eq⟩
  choose a ha using preimage
  have valg : MvPolynomial.eval b F * ∏ i : D.basisIndex, b i ≠ 0 := by
    simpa only [G,map_mul,map_prod,MvPolynomial.eval_X] using nonzero
  refine ⟨fun i ↦ a ⟨i⟩,fun i zero ↦ ?_,fun p ↦ hfU ?_⟩
  · exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul valg) _ (Finset.mem_univ (⟨i⟩ : D.basisIndex)))
      ((ha ⟨i⟩).symm.trans ((congrArg j zero).trans (map_zero j)))
  · change p ∈ D.parameterPoint (j ∘ fun i ↦ a ⟨i⟩) ⁻¹ᵁ D.parameterBase.basicOpen f
    rw [Scheme.preimage_basicOpen_top,hfF,D.parameterPoint_appTop_parameterBaseΓEquiv,Scheme.basicOpen_of_isUnit]
    · trivial
    · have eb : (fun i : D.basisIndex ↦ (j ∘ fun t ↦ a ⟨t⟩) i.down) = b := funext ha
      rw [eb]
      exact (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul valg)).map (Scheme.ΓSpecIso (.of D.k)).inv.hom

theorem bertiniOpen_geometricPoint_overLargeSubfield (D : FamilyDivisors.{0,0})
    (U : D.parameterBase.Opens) (nonempty : U.carrier.Nonempty) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [Finite K] (j : K →+* D.k), N < Nat.card K →
      ∃ a : Fin (Module.finrank D.k D.V) → K,
        ∀ p : Spec (.of D.k), D.parameterPoint (j ∘ a) p ∈ U := by
  obtain ⟨N,good⟩ := bertiniOpen_geometricPoint_overLargeSubfield_units D U nonempty
  refine ⟨N,fun K _ _ j large ↦ ?_⟩
  obtain ⟨a,_,point⟩ := good K j large
  exact ⟨a,point⟩

/-- When the target is arithmetically irreducible, every irreducible
component of a flat integral base change surjects onto it. Irreducibility
of the inverse image of a section in just that component then descends. -/
theorem irreducibleSection_of_oneComponent {Y X : Scheme.{0}} (π : Y ⟶ X)
    [Flat π] [IsIntegralHom π] [IrreducibleSpace X] (Z : irreducibleComponents Y)
    (T : Set X) (irr : IsIrreducible (π ⁻¹' T ∩ Z.val)) : IsIrreducible T := by
  let η := genericPoints.ofComponent Z
  have gen := genericPoints_map_of_generalizingMap π (Flat.generalizingMap π) η.property
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at gen
  have imageGen := (genericPoints.isGenericPoint_ofComponent Z).image π.continuous
  have eq : π '' Z.val = Set.univ := by
    rw [← (π.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ Z.property)).closure_eq,
      ← imageGen.def, show π (genericPoints.ofComponent Z).val = genericPoint X from gen]
    exact genericPoint_spec X
  have himage := irr.image π π.continuous.continuousOn
  rw [Set.image_preimage_inter,eq,Set.inter_univ] at himage
  exact himage

end DimensionGrowth
