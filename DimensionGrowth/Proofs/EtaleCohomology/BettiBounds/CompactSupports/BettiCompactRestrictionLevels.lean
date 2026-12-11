/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionLevelTrace
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBinaryCore
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricTopCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveLisseLevelDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.GoodTraceExistence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityInduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseDualityOfUnit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SeparatedCohomologicalDimensionBoundProof

/-! Duality at all dyadic precisions on a smooth affine chart. The
coextension of the compact dualizing sheaf is again its mod-two dualizing
sheaf and the induced trace is injective in the top compact group. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.LevelChange
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance cyclicCompactRestrictionSliceSheafify (Y : Scheme.{0}) (N : ℕ) (V : Y.Etale) :
    HasWeakSheafify (Y.smallEtaleTopology.over V) (ModuleCat.{1} (ZMod N)) :=
  haveI := Stacks.ConstantSheaf.hasSheafify_moduleCat.{1,0,0,1} (Y.smallEtaleTopology.over V) (ZMod N)
  inferInstance
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {U : Scheme.{0}} [IsAffine U]
    [IrreducibleSpace U] (d : ℕ) (f : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension d f]
    (j : CompactificationOf (Over.mk f)) (dim : topologicalKrullDim j.space ≤ d)
    (m : ℕ) [NeZero m]
local notation "Λ" => ZMod (2^m)
local notation "J" n:arg => etaleModuleExtensionByZero.{0,0} (ZMod n) j.immersion
local notation "D" n:arg => (J n).obj (unitSheaf (X:=U) n)
local notation "A" n:arg => unitSheaf (X:=j.space) n
local notation "hdv" => dvd_pow_self_of_neZero (p:=2) (m:=m)
local notation "lisse" n:arg G:arg => Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod n) U.smallEtaleTopology G

include dim in
theorem smoothLisseCyclicCompactPairing
    (t : Ext (A (2^m)) (D (2^m)) (2*d) →+ Λ) (ht : Function.Injective t)
    (G : EtaleModules.{0,0} (Λ) U) (hG : lisse (2^m) G) :
    Ext.IsDualityPerfect (A (2^m)) (D (2^m)) (2*d) t ((J (2^m)).obj G) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian U := {}
  let Λ₁ := A 2
  let D₁ := D 2
  let Dm := D (2^m)
  have hD : PowExact 2 m Dm := (powExact_constantSheaf_zmod 2 m U).map (J (2^m))
    (nsmul_id_unitSheaf (X:=U) (N:=2^m))
  let eD := (nonempty_coextend_extensionByZero_iso (p:=2) (m:=m) j.immersion
    (unitSheaf (X:=U) (2^m))).some ≪≫ (J 2).mapIso (unitSheafCoextendIso U 2 m).symm
  let τ := Ext.transportTrace (levelTrace j.space (hdv) t) (Iso.refl Λ₁) eD
  have hτ : Function.Injective τ := (smoothCompactLevelTrace_injective d f j m t ht).comp
    ((Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso (Z:=(coextend j.space (hdv)).obj Dm)
        (Iso.refl Λ₁).hom (2*d)).1.comp
      (Stacks.ExtAdjunction.postcomp_mk₀_bijective_of_isIso (X:=Λ₁) eD.inv (2*d)).1)
  have kill : 2 • 𝟙 D₁ = 0 := etaleModules_pow_nsmul_id (p:=2) (m:=1) D₁
  obtain ⟨t₁,eq⟩ := exists_comp_zmodPowEmbedding_eq 2 m (fun z ↦ nsmul_eq_zero_of_nsmul_id kill z) τ
  have inj : Function.Injective t₁ := by
    intro a b eq'
    apply hτ
    rw [← eq,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,eq']
  have unit : IsUnit (2:K) := (NeZero.ne (2:K)).isUnit
  have all : UnitPoincareDualityUpTo 2 K d := by
    intro e _ W p _ _ _ c hd tr hi
    exact isDualityPerfect_unitSheaf_of_isGoodTrace 2 (Purity.localPurity (k:=K) (ℓ:=2) unit)
      (Marmon.geometricBinaryPoincareCore K) e p c hd tr
      (isGoodTraceAux_of_injective unit (Marmon.geometricBinaryPointClass K) e e W p c tr hi)
  let P : ObjectProperty (EtaleModules.{0,0} (Λ) j.space) := fun F ↦
    ∃ H : EtaleModules.{0,0} (Λ) U, (lisse (2^m) H) ∧ Nonempty (F ≅ (J (2^m)).obj H)
  have closed : ∀ F, P F → P (cokernel (torsionCounit j.space F)) := by
    rintro F ⟨H,hH,⟨e⟩⟩
    exact ⟨_,isFiniteTypeLocallyConstant_cokernel_torsionCounit _ H hH,
      nonempty_cokernel_torsionCounit_extensionByZero_iso j.immersion H e⟩
  have extend (M : EtaleModules.{0,0} (ZMod 2) j.space) (q : ℕ) (φ : Ext M D₁ q →+ Λ) :=
    exists_comp_zmodPowEmbedding_eq 2 m (fun y ↦ nsmul_eq_zero_of_nsmul_id kill y) φ
  have h₁ : ∀ F, P F → Ext.IsDualityPerfect Λ₁ ((coextend j.space (hdv)).obj Dm) (2*d)
      (levelTrace j.space (hdv) t) ((coextend j.space (hdv)).obj F) := by
    rintro F ⟨H,hH,⟨e⟩⟩
    obtain ⟨V,hV,⟨c⟩⟩ := exists_isFiniteTypeLocallyConstant_coextend_iso j.immersion hH e
    refine Ext.isDualityPerfect_of_iso c.symm ?_
    rw [Ext.isDualityPerfect_transport_iff (levelTrace j.space (hdv) t) (Iso.refl Λ₁) eD]
    change Ext.IsDualityPerfect Λ₁ D₁ (2*d) τ _
    rw [← eq,
      Ext.isDualityPerfect_comp_iff_of_injective t₁ _ (injective_zmodPowEmbedding 2 m) _ (extend _)]
    exact lisseDualityOfUnitInput 2 K unit d all U f j dim t₁ inj V hV
  have hv : ∀ F, P F → ∀ q, 2*d < q → Subsingleton (Ext ((coextend j.space (hdv)).obj F)
      ((coextend j.space (hdv)).obj Dm) q) := by
    rintro F ⟨H,hH,⟨e⟩⟩ q hq
    obtain ⟨V,hV,⟨c⟩⟩ := exists_isFiniteTypeLocallyConstant_coextend_iso j.immersion hH e
    have : Nonempty U := IrreducibleSpace.toNonempty
    have : Subsingleton (Ext V (unitSheaf (X:=U) 2) q) :=
      cohomologicalDimensionInput_of_isAlgClosed 2 K U f d
        (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d f).le V _ hV q hq
    have : Subsingleton (Ext ((J 2).obj V) D₁ q) :=
      (Stacks.ExtAdjunction.mapExtAddHom_bijective (etaleModuleExtensionByZeroAdj.{0,0} (ZMod 2) j.immersion)
        V (unitSheaf (X:=U) 2) q).2.subsingleton
    exact subsingleton_ext_of_iso c eD q
  have hv₁ : ∀ F, P F → Subsingleton (Ext Λ₁ ((coextend j.space (hdv)).obj F) (2*d+1)) := fun F _ ↦
    subsingleton_ext_unitSheaf_of_proper j.toBase d dim _ _ (by omega)
  exact isDualityPerfect_of_coextend j.space hD t P closed h₁ hv₁ (fun F hF ↦
    subsingleton_ext_of_coextend j.space hD P closed hv F hF (2*d+1) (by omega)) _ ⟨G,hG,⟨Iso.refl _⟩⟩

end DimensionGrowth.BettiPhaseGraph
