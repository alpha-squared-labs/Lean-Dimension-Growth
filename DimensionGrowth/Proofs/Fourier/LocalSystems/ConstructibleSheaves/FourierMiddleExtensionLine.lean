/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierMiddleExtensionLocal
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleTensorPullback
import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero

/-! A lisse line on the unpunctured curve leaves the dimensions of all
boundary stalks of the ordinary direct image unchanged. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleBaseChange EtaleLinearHom ArtinSchreierTwist
attribute [local instance] Sheaf.monoidalCategory sliceDense
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U W X : Scheme.{0}} (u : U ⟶ W) [IsOpenImmersion u] (v : W ⟶ X) [IsOpenImmersion v]
    {S : Type} [Field S]
omit [IsOpenImmersion u] in
private theorem pointedLineTrivialization (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (L : Sheaf W.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : L.IsLocallyConstantIn W.smallEtaleTopology
      (fun E : ModuleCat.{0} S ↦ Nonempty (E ≅ ModuleCat.of S S)))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ W) :
    ∃ (B : W.Etale) (_ : (Scheme.pointSmallEtale s).fiber.obj B),
      Nonempty (Sheaf.over (J := U.smallEtaleTopology) (A := (ModuleCat.{0} S)) (F ⊗ (arithmeticPullback u (ModuleCat.{0} S)).obj L) ((etaleBaseChange u).obj B) ≅ F.over ((etaleBaseChange u).obj B)) := by
  obtain ⟨B,g,y,hg,hy⟩ := (covering_iff _).mp ((Sheaf.isLocallyConstantIn_iff (P := (fun E : ModuleCat.{0} S ↦ Nonempty (E ≅ ModuleCat.of S S))) L).mp lisse (baseObject W)) (s default)
  rw [eq_toBase g] at hy
  obtain ⟨b,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective s rfl B ⟨y,hy⟩
  obtain ⟨N,⟨e⟩,⟨h⟩⟩ := (locallyConstantSieve_arithmetic (ModuleCat.{0} S) L (fun E : ModuleCat.{0} S ↦ Nonempty (E ≅ ModuleCat.of S S)) g).mp hg
  let D := (etaleBaseChange u).obj B
  let a := pullback.fst B.hom u
  let d := ((arithmeticPullbackSquare (ModuleCat.{0} S) u B.hom D.hom a pullback.condition.symm).app L) ≪≫
    (arithmeticPullback a (ModuleCat.{0} S)).mapIso (h ≪≫ (constantSheaf B.left.smallEtaleTopology (ModuleCat.{0} S)).mapIso e) ≪≫
    arithmeticPullbackConstant (ModuleCat.{0} S) a (ModuleCat.of S S)
  let P := arithmeticPullback D.hom (ModuleCat.{0} S)
  let hD := d ≪≫ (Sheaf.tensorUnitIsoConstantSheaf D.left.smallEtaleTopology (ModuleCat.{0} S)).symm
  have := pullbackTensor_isIso D.hom F ((arithmeticPullback u (ModuleCat.{0} S)).obj L)
  let e := asIso (Functor.OplaxMonoidal.δ P F ((arithmeticPullback u (ModuleCat.{0} S)).obj L)) ≪≫
    (Iso.refl _ ⊗ᵢ hD) ≪≫ ρ_ (P.obj F)
  exact ⟨B,b,⟨(sliceSheafEquiv (ModuleCat.{0} S) D).fullyFaithfulFunctor.preimageIso
    ((arithmeticPullbackOver (ModuleCat.{0} S) D (F ⊗ (arithmeticPullback u (ModuleCat.{0} S)).obj L)).symm ≪≫ e ≪≫ arithmeticPullbackOver (ModuleCat.{0} S) D F)⟩⟩

/-- At each actual geometric boundary stalk, filling the punctures after
twisting by a lisse line gives a module isomorphic to the untwisted stalk. -/
def middleExtension_lineStalk (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (L : Sheaf W.smallEtaleTopology (ModuleCat.{0} S))
    (lisse : L.IsLocallyConstantIn W.smallEtaleTopology
      (fun E : ModuleCat.{0} S ↦ Nonempty (E ≅ ModuleCat.of S S)))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((extensionByZero v S).obj ((push u S).obj (F ⊗ (arithmeticPullback u (ModuleCat.{0} S)).obj L))) ≅
      (Scheme.pointSmallEtale s).sheafFiber.obj ((extensionByZero v S).obj ((push u S).obj F)) :=
  middleExtension_boundaryStalk u v s _ _ (fun t _ ↦ pointedLineTrivialization u F L lisse t)

section Rank
variable {K I : Type} [Field K] [IsAlgClosed K] [Fintype I] [Finite S] [PreirreducibleSpace U]
    (p : I → (Spec (.of K) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x : X, x ∉ Set.range (u ≫ v) ↔ ∃ i, p i default = x)
    (outer : ∃ x ∈ closure (Set.range (u ≫ v)), x ∉ Set.range v)

include outer boundary distinct in
/-- A twist by any line lisse on the whole affine curve contributes
the same boundary correction as the untwisted sheaf. -/
theorem middleExtension_firstRank_line
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (L : Sheaf W.smallEtaleTopology (ModuleCat.{0} S))
    (lL : L.IsLocallyConstantIn W.smallEtaleTopology
      (fun E : ModuleCat.{0} S ↦ Nonempty (E ≅ ModuleCat.of S S))) :
    let T := F ⊗ (arithmeticPullback u (ModuleCat.{0} S)).obj L
    ∀ {A : ObjectProperty (ModuleCat.{0} S)}, T.IsLocallyConstantIn U.smallEtaleTopology A →
      Finite ((fourierCompactModuleFunctor (u ≫ v) S 1).obj T) →
      Module.finrank S ((fourierCompactModuleFunctor (u ≫ v) S 1).obj T) =
        (∑ i, Module.finrank S (((Scheme.pointSmallEtale (p i)).sheafFiber (A := ModuleCat.{0} S)).obj
          ((extensionByZero v S).obj ((push u S).obj F)))) +
        Module.finrank S ((fourierCompactModuleFunctor v S 1).obj ((push u S).obj T)) := by
  dsimp only
  intro A lT fin
  apply (middleExtension_firstRank p u v outer _ lT distinct boundary fin).trans
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦
    (middleExtension_lineStalk u v F L lL (p i)).toLinearEquiv.finrank_eq)

end Rank
end DimensionGrowth.Fourier
