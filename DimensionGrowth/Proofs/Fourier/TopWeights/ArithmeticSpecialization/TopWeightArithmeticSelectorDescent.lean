/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPointedPrincipalChart
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformSelectorTests

/-! Simultaneous arithmetic descent of the marked parameter chart and the
entire tree selecting the original signed compact coefficients. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 600000

/-- Descend a whole open-closed tree along a morphism once each of its
finitely many open tests has a lift. Both children are preserved. -/
theorem OpenClosedCut.exists_pull_of_liftedOpens {X Y : Scheme.{0}} (f : Y ⟶ X) (T : OpenClosedCut Y)
    (lifts : ∀ O ∈ T.opens, ∃ U : X.Opens, f ⁻¹ᵁ U = O) :
    ∃ T₀ : OpenClosedCut X, T₀.pull f = T := by
  classical
  induction T with
  | retain => exact ⟨.retain,rfl⟩
  | discard => exact ⟨.discard,rfl⟩
  | branch O l r il ir =>
    obtain ⟨U,eq⟩ := lifts O (Finset.mem_insert_self ..)
    obtain ⟨l₀,el⟩ := il (fun V h ↦ lifts V (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
    obtain ⟨r₀,er⟩ := ir (fun V h ↦ lifts V (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))
    exact ⟨.branch U l₀ r₀,by rw [OpenClosedCut.pull,eq,el,er]⟩

variable {k : Type} [Field k] [Fintype k] {p m : ℕ} {A : Type} [CommRing A] [IsNoetherianRing A]
local notation "Ω" => Alg k
local notation "loc" I:arg g:arg => Localization.Away (Ideal.Quotient.mk (I) (g))

/-- A single finite field defines the principal equations and marked
point, together with an ambient polynomial tree pulling back to the
specified tree on every prime of a presented affine source. -/
theorem pointedPrincipalParameter_descent_withCut (J : Ideal (Poly Ω p)) (h : Poly Ω p)
    (z : Vec Ω p) (on : z ∈ zeroLocus Ω J) (nz : eval z h ≠ 0) (π : Poly Ω m →+* A)
    (surj : Function.Surjective π) (T : OpenClosedCut (Spec (.of A))) :
    ∃ K : IntermediateField k Ω, FiniteDimensional k K ∧ Finite K ∧
      ∃ (I : Ideal (Poly K p)) (g : Poly K p) (a : (loc I g) →ₐ[K] K)
        (T₀ : OpenClosedCut (Spec (.of (Poly K m)))),
        I.map (MvPolynomial.map (algebraMap K Ω)) = J ∧ MvPolynomial.map (algebraMap K Ω) g = h ∧
        extendVec (algebraMap K Ω) (principalPolynomialPointsEquiv I g a).val = z ∧
        T₀.pull (Spec.map (CommRingCat.ofHom (π.comp (MvPolynomial.map (algebraMap K Ω))))) = T := by
  classical
  choose rows test using fun O : (Spec (.of A)).Opens ↦
    DimensionGrowth.Fourier.liftedOpenTests π surj O
  let polys := T.opens.biUnion rows
  let coeffs := polys.biUnion fun P ↦ P.coeffs
  obtain ⟨K,fd,fin,contains,I,g,idealEq,cut,a,coord⟩ :=
    pointedPrincipalParameter_descent_withCoefficients coeffs J h z on nz
  let φ := MvPolynomial.map (σ:=Fin m) (algebraMap K Ω)
  have lift (t) (ht : t ∈ polys) : t ∈ Set.range φ := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    exact ⟨⟨c,contains c (Finset.mem_biUnion.mpr ⟨t,ht,hc⟩)⟩,rfl⟩
  let v := Spec.map (CommRingCat.ofHom (π.comp φ))
  obtain ⟨T₀,eq⟩ := T.exists_pull_of_liftedOpens v (by
    intro O ho
    let row (t : rows O) := (lift t.val (Finset.mem_biUnion.mpr ⟨O,ho,t.property⟩)).choose
    let U : (Spec (.of (Poly K m))).Opens :=
      ⟨(PrimeSpectrum.zeroLocus (Set.range row))ᶜ,(PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl⟩
    refine ⟨U,TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)⟩
    apply not_iff_not.mp
    change ¬ (v x ∉ PrimeSpectrum.zeroLocus (Set.range row)) ↔ x ∉ O
    rw [not_not,test O x,PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro sub t ht
      have mem := sub (Set.mem_range_self (f:=row) ⟨t,ht⟩)
      change π (φ (row ⟨t,ht⟩)) ∈ x.asIdeal at mem
      rwa [(lift t (Finset.mem_biUnion.mpr ⟨O,ho,ht⟩)).choose_spec] at mem
    · rintro all _ ⟨t,rfl⟩
      change π (φ (row t)) ∈ x.asIdeal
      rw [(lift t.val (Finset.mem_biUnion.mpr ⟨O,ho,t.property⟩)).choose_spec]
      exact all _ t.property)
  exact ⟨K,fd,fin,I,g,a,T₀,idealEq,cut,coord,eq⟩

end DimensionGrowth.Deligne
