/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierUnramifiedPunctures
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveConductorRank
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamental.FundamentalGroupTheorem

/-! Removing unramified points from an actual finite residual curve system,
including nontrivial simple systems with arbitrary first compact rank. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped Classical
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K S V : Type} [Field K] [IsAlgClosed K] [Field S] [Finite S] [CharP S 2]
    [AddCommGroup V] [Module S V] [Finite V] {W : Scheme.{0}} [IrreducibleSpace W]
    (v : W ⟶ binaryProjectiveLine K) [IsOpenImmersion v] {ρ : Representation S (GeometricGroup K) V}
    (A : GenericCurveLocalSystem K v ρ)

omit [IsAlgClosed K] in
/-- At every geometric point the small-site stalk has the cardinality of the
given generic representation. The comparison uses the finite étale cover
representing the underlying set of this same residual sheaf. -/
theorem GenericCurveLocalSystem.stalkCard (x : GeometricPoint W) :
    Nat.card (((Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{0} S)).obj A.F) =
      Nat.card S ^ finrank S V := by
  let := Fintype.ofFinite S
  let e := (nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace W x (curveGeometricGenericPoint K v)).some
  let iso := e.app (residualFibreCover (U:=W) A.F A.lisse)
  exact (Nat.card_congr ((residualCoverStalkEquiv A.F A.lisse x).trans
    (iso.toEquiv.trans A.fibre.symm))).trans (Module.natCard_eq_pow_finrank (K:=S) (V:=V))

/-- For a nontrivial generic curve representation, every unramified point
removed from its lisse open adds precisely the generic rank to the first
compact Betti number. The old first compact group need only be finite. -/
theorem GenericCurveLocalSystem.firstRank_removeUnramified [NeZero (2:K)]
    {U : Scheme.{0}} (u : U ⟶ W) [IsOpenImmersion u] {I : Type} [Fintype I]
    (p : I → (Spec (.of K) ⟶ binaryProjectiveLine K)) [∀ i, IsClosedImmersion (p i)]
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x, x∉Set.range (u≫v) ↔ ∃ i,p i default=x)
    (nontrivial : ∃ g,ρ g≠1) (finite : Finite (compactCohomology v A.F 1)) :
    finrank S ((fourierCompactModuleFunctor (u≫v) S 1).obj ((arithmeticPullback u (ModuleCat.{0} S)).obj A.F)) =
      (Finset.univ.filter (fun i ↦ p i default∈Set.range v)).card * finrank S V +
        finrank S ((fourierCompactModuleFunctor v S 1).obj A.F) := by
  apply unramifiedPunctures_firstRank_of_stalkCard u v p distinct boundary A.F (finrank S V) _ _ finite
  · intro t
    exact A.stalkCard v { residueField := K, hom := t }
  · exact A.compactZero_of_nontrivial nontrivial


/-- For a nontrivial irreducible residual system, the Euler formula on its
larger lisse open already gives the expected first compact rank after any
finite enlargement of the punctures. Only the old Swan conductors occur. -/
theorem GenericCurveLocalSystem.firstRank_removeUnramified_of_euler [NeZero (2:K)]
    {U : Scheme.{0}} (u : U ⟶ W) [IsOpenImmersion u] {I : Type} [Fintype I]
    (p : I → (Spec (.of K) ⟶ binaryProjectiveLine K)) [∀ i, IsClosedImmersion (p i)]
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x, x∉Set.range (u≫v) ↔ ∃ i,p i default=x)
    (simple : ρ.IsIrreducible) (nontrivial : ∃ g,ρ g≠1) (finite : Finite (compactCohomology v A.F 1))
    [Fintype (punctures K v)] (O : punctures K v → ValuationSubring (GenericPoint K))
    (old : A.eulerPoincare O) :
    (finrank S ((fourierCompactModuleFunctor (u≫v) S 1).obj ((arithmeticPullback u (ModuleCat.{0} S)).obj A.F)):ℝ) =
      (finrank S V:ℝ)*((Fintype.card I:ℝ)-2) + ∑ x,(coefficientSwan (O x) ρ).toReal := by
  classical
  let oldPoints := Finset.univ.filter (fun i ↦ p i default∉Set.range v)
  let g (i : oldPoints) : punctures K v := ⟨p i.val default,(Finset.mem_filter.mp i.property).2⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j eq
      exact Subtype.ext (distinct (congrArg Subtype.val eq))
    · intro x
      have outside : x.val∉Set.range (u≫v) := by
        rintro ⟨y,ey⟩
        exact x.property ⟨u y,ey⟩
      obtain ⟨i,eq⟩ := (boundary x.val).mp outside
      exact ⟨⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ x.property⟩⟩,Subtype.ext eq⟩
  have card : oldPoints.card=Nat.card (punctures K v) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr (Equiv.ofBijective g bij)
  have parts := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i ↦ p i default∈Set.range v)
  change _ + oldPoints.card=Finset.univ.card at parts
  rw [card,Finset.card_univ] at parts
  have first := (A.eulerPoincare_iff_firstRank nontrivial O).mp old
  have : Subsingleton ((fourierCompactModuleFunctor v S 2).obj A.F) := A.compactTwo_of_irreducible simple nontrivial
  rw [show finrank S ((fourierCompactModuleFunctor v S 2).obj A.F)=0 from finrank_zero_of_subsingleton,Nat.cast_zero,zero_add] at first
  rw [firstRank_removeUnramified v A u p distinct boundary nontrivial finite,Nat.cast_add,Nat.cast_mul,
    first,←parts,Nat.cast_add]
  ring

end DimensionGrowth.Fourier
