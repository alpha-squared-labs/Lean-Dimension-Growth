/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.IntegralDirectImagePasting
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.SmallEtaleDerivedIdentity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.FiniteDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ClosedComplement
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ModuleBaseChangeFromAbelian
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.LadderAssembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedGeometricStalkSections

/-! The closed-support term in the localization sequence of the incidence
square satisfies exchange without a transversality condition. This is
integral base change along a closed immersion and pasting. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology CategoryTheory.Pretriangulated

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard
universe u

section Boundary

variable {P H X Z : Scheme.{u}} (f : X ⟶ P) (fZ : Z ⟶ H) (i : H ⟶ P) (v : Z ⟶ X)
  (sq : IsPullback fZ v i f) [IsClosedImmersion i]

/-- Direct image from the closed part of the source always satisfies the
cartesian exchange for the closed inclusion in the target. -/
theorem closedSupportedExchange (G : Sheaf Z.smallEtaleTopology Ab.{u+1}) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb i f fZ v sq.w q).app ((smallEtalePushforwardAb v).obj G)) := by
  have : IsClosedImmersion v := MorphismProperty.of_isPullback sq inferInstance
  have vsq : IsPullback (𝟙 Z) (𝟙 Z) v v := IsKernelPair.id_of_mono v
  have isq : IsPullback (𝟙 H) (𝟙 H) i i := IsKernelPair.id_of_mono i
  have wc : (𝟙 Z ≫ fZ) ≫ i = 𝟙 Z ≫ v ≫ f := by simpa using sq.w
  apply (isIso_higherBaseChangeMapAb_app_pushforward_iff i f fZ v v (𝟙 Z) (𝟙 Z) sq.w vsq wc q G).mpr
  rw [isIso_higherBaseChangeMapAb_app_iff]
  let M := (DerivedCategory.Plus.singleFunctor (Sheaf Z.smallEtaleTopology Ab.{u+1}) 0).obj G
  have wid : fZ ≫ 𝟙 H = 𝟙 Z ≫ fZ := by simp
  have : IsIso ((smallEtaleDerivedBaseChangeAb (𝟙 H) fZ fZ (𝟙 Z) wid).app M) := by
    rw [smallEtaleDerivedBaseChangeAb_id_app fZ (𝟙 H) (𝟙 Z) rfl rfl wid]
    infer_instance
  have := isIso_smallEtaleDerivedBaseChangeAb_of_isIntegralHom i i (𝟙 H) (𝟙 H) isq
  have : IsIso ((smallEtaleDerivedBaseChangeAb i (v ≫ f) (𝟙 Z ≫ fZ) (𝟙 Z) wc).app M) := by
    rw [smallEtaleDerivedBaseChangeAb_eq_derivedVPaste_app i i (𝟙 H) (𝟙 H) fZ fZ (𝟙 Z)
      isq.w wid (v ≫ f) sq.w.symm (𝟙 Z ≫ fZ) (by simp) wc M]
    infer_instance
  exact Functor.map_isIso _ ((smallEtaleDerivedBaseChangeAb i (v ≫ f) (𝟙 Z ≫ fZ) (𝟙 Z) wc).app M)

/-- Removing the closed part of a sheaf satisfying exchange kills the
restriction to the boundary of its derived direct image. This yields the
closed half of the extension-by-zero exchange for the open complement. -/
theorem openComplement_derivedBoundaryZero {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (ranges : Set.range j.base = (Set.range v.base)ᶜ)
    (F : Sheaf X.smallEtaleTopology Ab.{u+1})
    (exchange : ∀ q, IsIso ((higherBaseChangeMapAb i f fZ v sq.w q).app F)) :
    IsZero ((smallEtalePullbackAb i).rightDerivedFunctorPlus.obj
      ((smallEtalePushforwardAb f).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology Ab.{u+1}) 0).obj
          ((extensionByZero.{u,0} j).obj ((etaleRestriction.{u,0} j).obj F))))) := by
  have : IsClosedImmersion v := MorphismProperty.of_isPullback sq inferInstance
  let S := openClosedShortComplex.{u,0} v j ranges F
  have hS := openClosedShortComplex_shortExact.{u,0} v j ranges F
  let sing := DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology Ab.{u+1}) 0
  let A := (smallEtalePushforwardAb f).rightDerivedFunctorPlus ⋙ (smallEtalePullbackAb i).rightDerivedFunctorPlus
  let B := (smallEtalePullbackAb v).rightDerivedFunctorPlus ⋙ (smallEtalePushforwardAb fZ).rightDerivedFunctorPlus
  let θ := smallEtaleDerivedBaseChangeAb i f fZ v sq.w
  have : IsIso (θ.app (sing.obj S.X₂)) :=
    isIso_smallEtaleDerivedBaseChangeAb_app_single_of_forall i f fZ v sq.w F exchange
  have : IsIso (θ.app (sing.obj S.X₃)) :=
    isIso_smallEtaleDerivedBaseChangeAb_app_single_of_forall i f fZ v sq.w S.X₃
      (fun n => closedSupportedExchange f fZ i v sq _ n)
  have : IsIso ((smallEtalePullbackAb v).map S.g) :=
    (NatIso.isIso_map_iff (smallEtalePullbackAbIsoEtaleAbelianInverseImage v) S.g).2
      (isIso_etaleAbelianInverseImage_map_unit.{u,0} v F)
  have : IsIso ((sing ⋙ (smallEtalePullbackAb v).rightDerivedFunctorPlus).map S.g) :=
    (NatIso.isIso_map_iff (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
      (smallEtalePullbackAb v) 0) S.g).1
      (Functor.map_isIso (DerivedCategory.Plus.singleFunctor _ 0) ((smallEtalePullbackAb v).map S.g))
  have : IsIso (B.map (sing.map S.g)) :=
    Functor.map_isIso _ ((sing ⋙ (smallEtalePullbackAb v).rightDerivedFunctorPlus).map S.g)
  have : IsIso (A.map (sing.map S.g) ≫ θ.app (sing.obj S.X₃)) := by
    rw [show A.map (sing.map S.g) ≫ θ.app (sing.obj S.X₃) =
      θ.app (sing.obj S.X₂) ≫ B.map (sing.map S.g) from θ.naturality _]
    infer_instance
  have : IsIso (A.map (sing.map S.g)) := IsIso.of_isIso_comp_right _ (θ.app (sing.obj S.X₃))
  have hd := mapTriangle_derivedBaseChangeSource_distinguished i f hS
  exact Triangle.isZero₁_of_isIso₂ _ hd (show IsIso (A.map (sing.map S.g)) by assumption)

/-- Vanishing of all cohomology sheaves on the closed boundary. -/
theorem openComplement_boundaryZero {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (ranges : Set.range j.base = (Set.range v.base)ᶜ)
    (F : Sheaf X.smallEtaleTopology Ab.{u+1})
    (exchange : ∀ q, IsIso ((higherBaseChangeMapAb i f fZ v sq.w q).app F)) (q : ℕ) :
    IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb f).rightDerived q).obj
      ((extensionByZero.{u,0} j).obj ((etaleRestriction.{u,0} j).obj F)))) := by
  have hz := openComplement_derivedBoundaryZero f fZ i v sq j ranges F exchange
  exact IsZero.of_iso (Functor.map_isZero (DerivedCategory.Plus.homologyFunctor _ (q : ℤ)) hz)
    ((baseChangeSourceIso i f q).app _)

/-- Higher direct image commutes with extension by zero on the incidence complement. This is the
cohomology-sheaf form of the open/closed exchange in N. M. Katz, *Affine cohomological
transforms, perversity, and monodromy*, Appendix A.2–3. -/
def openComplementExchangeIso {U V : Scheme.{u}} (j : U ⟶ X) (jP : V ⟶ P)
    (fU : U ⟶ V) (cart : IsPullback fU j jP f)
    [IsOpenImmersion j] [IsOpenImmersion jP]
    (ranges : Set.range j.base = (Set.range v.base)ᶜ)
    (rangesP : Set.range jP.base = (Set.range i.base)ᶜ) (F : Sheaf X.smallEtaleTopology Ab.{u+1})
    (exchange : ∀ q, IsIso ((higherBaseChangeMapAb i f fZ v sq.w q).app F)) (q : ℕ) :
    ((smallEtalePushforwardAb f).rightDerived q).obj ((extensionByZero.{u,0} j).obj
        ((etaleRestriction.{u,0} j).obj F)) ≅
      (extensionByZero.{u,0} jP).obj (((smallEtalePushforwardAb fU).rightDerived q).obj
        ((etaleRestriction.{u,0} j).obj F)) := by
  let L := (etaleRestriction.{u,0} j).obj F
  let E := (extensionByZero.{u,0} j).obj L
  let N := ((smallEtalePushforwardAb f).rightDerived q).obj E
  have hz := openComplement_boundaryZero f fZ i v sq j ranges F exchange q
  have : IsIso ((extensionByZeroAdj.{u,0} jP).counit.app N) :=
    isIso_counit_of_isZero_inverseImage i jP rangesP N
      (IsZero.of_iso hz ((smallEtalePullbackAbIsoEtaleAbelianInverseImage i).app N).symm)
  have : IsIso ((higherBaseChangeMapAb jP f fU j cart.w q).app E) :=
    isIso_higherBaseChangeMapAb_app_of_isOpenImmersion cart q E
  let openIso := ((smallEtalePullbackAbIsoEtaleRestriction jP).app N).symm ≪≫
    asIso ((higherBaseChangeMapAb jP f fU j cart.w q).app E) ≪≫
      ((smallEtalePushforwardAb fU).rightDerived q).mapIso
        (((smallEtalePullbackAbIsoEtaleRestriction j).app E) ≪≫
          (asIso ((extensionByZeroAdj.{u,0} j).unit.app L)).symm)
  exact (asIso ((extensionByZeroAdj.{u,0} jP).counit.app N)).symm ≪≫
    (extensionByZero.{u,0} jP).mapIso openIso

end Boundary

end DimensionGrowth.BettiIncidenceBaseChange
