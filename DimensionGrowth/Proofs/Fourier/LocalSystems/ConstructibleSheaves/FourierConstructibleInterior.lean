/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSheaf
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalBoundaryExcision

/-! Realize the constructible domain while retaining the original sheaf on
the whole open union of marked components. This gives a comparison of the
actual finite-coefficient groups in the entire range above the boundary. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ZeroObject
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

/-- The sheaf has the original geometric stalk at every point of the
constructible set and the zero stalk at every other geometric point. -/
def FourierConstructibleStalks {V : Scheme.{0}} (S : Set V)
    (F H : Sheaf V.smallEtaleTopology M) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ V),
    (p default ∈ S → Nonempty ((Scheme.pointSmallEtale p).sheafFiber.obj H ≅
      (Scheme.pointSmallEtale p).sheafFiber.obj F)) ∧
    (p default ∉ S → IsZero ((Scheme.pointSmallEtale p).sheafFiber.obj H))

/-- The full sheaf, with the genuine restriction isomorphism on the
specified interior. No locally closed hypothesis on S is needed. -/
theorem fourierConstructibleSheaf_interior {V : Scheme.{0}} {S : Set V} (hS : IsConstructible S)
    (O : V.Opens) (inside : (O : Set V) ⊆ S) (F : Sheaf V.smallEtaleTopology M) :
    ∃ H : Sheaf V.smallEtaleTopology M, FourierConstructibleStalks S F H ∧
      Nonempty ((arithmeticPullback O.ι M).obj H ≅ (arithmeticPullback O.ι M).obj F) := by
  obtain ⟨L,hL⟩ := constructibleChoice_exists hS F (0 : Sheaf V.smallEtaleTopology M)
  refine ⟨constructibleOpenChoice O F L,?_,⟨constructibleOpenChoice_restriction O F L⟩⟩
  intro Ω _ _ p
  constructor
  · intro mem
    by_cases h : p default ∈ O
    · exact ⟨constructibleOpenChoice_inside O F L p h⟩
    · exact ⟨constructibleOpenChoice_outside O F L p h ≪≫ ((hL Ω p).1 mem).some⟩
  · intro out
    let P := (Scheme.pointSmallEtale p).sheafFiber (A := M)
    have empty := P.map_isZero (isZero_zero (Sheaf V.smallEtaleTopology M))
    exact empty.of_iso (constructibleOpenChoice_outside O F L p (fun h ↦ out (inside h)) ≪≫ ((hL Ω p).2 out).some)

/-- Transport a sheaf isomorphism on an interior open to an individual chart. -/
def fourierRestriction_insideOpen {U V : Scheme.{0}} (v : U ⟶ V) (O : V.Opens)
    (inside : Set.range v ⊆ (O : Set V)) {F H : Sheaf V.smallEtaleTopology M}
    (e : (arithmeticPullback O.ι M).obj H ≅ (arithmeticPullback O.ι M).obj F) :
    (arithmeticPullback v M).obj H ≅ (arithmeticPullback v M).obj F := by
  let u := IsOpenImmersion.lift O.ι v (by rwa [Scheme.Opens.range_ι])
  have comp : u ≫ O.ι = v := IsOpenImmersion.lift_fac ..
  let t (A : Sheaf V.smallEtaleTopology M) :=
    eqToIso (congrArg (fun f : U ⟶ V ↦ (arithmeticPullback f M).obj A) comp.symm) ≪≫
      (arithmeticPullbackComp M u O.ι).app A
  exact t H ≪≫ (arithmeticPullback u M).mapIso e ≪≫ (t F).symm

/-- For a constructible fibre on the affine closure, a sheaf with exactly
the required stalks has the same leading compact groups as the uncut
sheaf. The same sheaf H works in all the displayed cohomological degrees. -/
theorem fourierOriginalConstructible_leadingGroups {k : Type} [Field k] [Fintype k] {n e N : ℕ}
    {S : Set (Vec (Alg k) n)} (dim : affineDim S = ↑(e+1)) {P : Poly (Alg k) n}
    (y : {C | topComponent S C (e+1)} → Fin (e+1) → Poly (Alg k) n)
    (t : {C | topComponent S C (e+1)} → Fin (e+1)) (g : {C | topComponent S C (e+1)} → Poly (Alg k) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C)) :
    let V := Spec (.of (Poly (Alg k) n ⧸ vanishingIdeal (Alg k) S))
    let v := fun C ↦ fourierChartInClosure dim C (y C) (g C)
    ∀ {D : Set V}, IsConstructible D → (∀ C, Set.range (v C) ⊆ D) →
      ∀ (F : Sheaf V.smallEtaleTopology M), ∃ H : Sheaf V.smallEtaleTopology M, FourierConstructibleStalks D F H ∧
      ∀ {X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of (Alg k))) [IsProper f],
        FourierFiniteTypeDimensionBound (Alg k) e → ∀ m : ℕ, 0 < m → (m : R) = 0 →
        ∀ q : ℕ, 2*e ≤ q → Nonempty (compactCohomology j H (q+2) ≃+ compactCohomology j F (q+2)) := by
  intro V v D construct inside F
  obtain ⟨O,_,_,_,_,_,rangeO⟩ := (fourierPhaseCharts_closedBoundary dim y t g charts).openUnion
  have cover : (O : Set V) = ⋃ C, Set.range (v C) := by rwa [← Scheme.Opens.range_ι]
  obtain ⟨H,stalk,iso⟩ := fourierConstructibleSheaf_interior construct O (by rw [cover]; exact Set.iUnion_subset inside) F
  refine ⟨H,stalk,?_⟩
  intro X j _ f _ bound m pos ann q high
  have : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  let split (L : Sheaf V.smallEtaleTopology M) :=
    fourierOriginalClosure_compactProduct dim y t g charts j f bound L m pos ann q high
  refine ⟨(split H).trans ((AddEquiv.piCongrRight fun C ↦ ?_).trans (split F).symm)⟩
  let E := fourierRestriction_insideOpen (v C) O (by rw [cover]; exact fun _ h ↦ Set.mem_iUnion.mpr ⟨C,h⟩) iso.some
  let A := extensionByZero (v C ≫ j) R ⋙ sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0,0} X.smallEtaleTopology (q+2)
  exact (A.mapIso E).addCommGroupIsoToAddEquiv

end DimensionGrowth
