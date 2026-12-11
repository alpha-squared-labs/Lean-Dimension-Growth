/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilLisseBaseChange
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAbsoluteFrobeniusSite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleForgetBaseChange
import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangeCoefficientIso
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherDirectImageCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsNoncomm

/-! Recover the original integral module structure from the additive
comparison at a finite precision. Every ℓ-adic scalar acts there by
its integral approximation at that precision. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleSpecialization EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "R" => ℤ_[ℓ]

private theorem smul_appr {M : Type*} [AddCommGroup M] [Module (R) M] (m : ℕ)
    (ann : ∀ x : M, ℓ^m • x = 0) (c : R) (x : M) : c • x = c.appr m • x := by
  have b := Ideal.mem_span_singleton.mp (PadicInt.appr_spec (p := ℓ) m c)
  obtain ⟨d,hd⟩ := b
  have zero : (c - (c.appr m : R)) • x = 0 := by
    rw [hd,mul_comm,mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,ann,smul_zero]
  rwa [sub_smul,Nat.cast_smul_eq_nsmul,sub_eq_zero] at zero

variable {Y : Scheme.{0}}
local notation "J" => Y.smallEtaleTopology
local notation "M" => ModuleCat.{1} (R)
local notation "forgetAb" => sheafCompose (J) (forget₂ (M) AddCommGrpCat.{1})

/-- An isomorphism of the underlying abelian sheaves of finite-precision
integral modules is already linear over the ℓ-adic integers. -/
def finitePadicSheafIso (m : ℕ) (F G : Sheaf (J) (M))
    (e : (forgetAb).obj F ≅ (forgetAb).obj G)
    (ann : ∀ V (x : G.obj.obj V), ℓ^m • x = 0) : F ≅ G := by
  let h V := ((sheafToPresheaf (J) AddCommGrpCat.{1}).mapIso e).app V
  let b V : F.obj.obj V ≃+ G.obj.obj V := (h V).addCommGroupIsoToAddEquiv
  have kill V (x : F.obj.obj V) : ℓ^m • x = 0 := by
    apply (b V).injective
    rw [map_nsmul,map_zero]
    exact ann V _
  let equiv V : F.obj.obj V ≃ₗ[R] G.obj.obj V := {
    toAddEquiv := b V
    map_smul' := fun c x ↦ by
      change b V (c • x) = c • b V x
      rw [smul_appr ℓ m (kill V),smul_appr ℓ m (ann V),map_nsmul] }
  exact ObjectProperty.isoMk _ (NatIso.ofComponents (fun V ↦ (equiv V).toModuleIso)
    fun {V W} f ↦ by
      apply ModuleCat.hom_ext
      ext x
      exact ConcreteCategory.congr_hom (e.hom.hom.naturality f) x)

variable {X U : Scheme.{0}} (f : X ⟶ Y) (j : U ⟶ Y) (i n : ℕ)
open EndpointOrthogonality EtaleSiteComparison
attribute [local instance] moduleCat_hasLimitsOfSize coeffSheaf bigAdjoint adjointPush largeSheafify
local notation "m" => ℓ^(n+1)
local notation "Λ" => ZMod (m)
local notation "ρ" => PadicInt.toZModPow (p := ℓ) (n+1)
local notation "N" => ModuleCat.{0} (R)
local notation "A" => AddCommGrpCat.{1}
local notation "T" => (directImageTower ℓ f i).obj (op n)
local notation "F" => ((Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (Λ) f).rightDerived i).obj
  ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} (Λ))).obj (ModuleCat.of (Λ) (ULift.{1} (Λ))))
local notation "C" => (etaleModuleInverseImage.{0,0} (Λ) j).obj (F)
local notation "H" => (arithmeticPullback j (N)).obj (T)
local notation "L" => sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (R))
local notation "res" => ModuleCat.restrictScalars.{1} (ρ)
local notation "G" => (sheafCompose U.smallEtaleTopology (res)).obj (C)
local notation "forgetLift" => forget₂ (N) AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1,0}

/-- After arbitrary inverse image the actual small integral module at
each precision is the cyclic direct image with its scalars restricted. -/
def towerLevel_restrictedCyclicIso : (L).obj (H) ≅ (G) := by
  let ab := etaleAbelianInverseImage.{0,0} j
  let cmp := coefficientPullbackMate (forgetLift) j
  have : IsIso cmp := coefficientPullbackMate_forgetLift_isIso («R» := R) j
  let v : smallEtaleSheafPullback (A) j ≅ ab := arithmeticPullbackStacksIso j (A)
  let e := ((asIso cmp).app (T)).symm ≪≫ v.app _ ≪≫ ab.mapIso
    (directImageTower_cyclicIso ℓ f i n ≪≫ (cyclicDirectImageForgetIso f (m) i).symm) ≪≫
    (etaleModuleForgetInverseImageIso.{0,0} (Λ) j).app (F)
  apply finitePadicSheafIso ℓ (n+1) ((L).obj (H)) (G) e
  change ∀ V (x : (C).obj.obj V), (m) • x = 0
  intro V x
  rw [← Nat.cast_smul_eq_nsmul (Λ),ZMod.natCast_self,zero_smul]

local instance (W : U.Etale) (S : Type) [Ring S] : HasWeakSheafify (U.smallEtaleTopology.over W) (ModuleCat.{1} S) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} U.smallEtaleTopology S W
  inferInstance

/-- Finite local models for the cyclic module provide finite local models
for the original ℓ-adic module on exactly the same base. -/
theorem towerLevel_finiteLisse_of_cyclic
    (lc : IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ) U.smallEtaleTopology (C)) :
    (H).IsLocallyConstantIn U.smallEtaleTopology (ModuleCat.isFG (R)) := by
  apply Deligne.smallModule_finiteLisse_of_lift U (R) _ _ (towerLevel_restrictedCyclicIso ℓ f j i n)
  apply isFiniteTypeLocallyConstant_restrictScalarsSheafNoncomm.{1,0,0,0,1} (ρ) U.smallEtaleTopology _ _ lc
  intro E fg
  have : Module.Finite (Λ) E := fg
  have : Finite E := Module.finite_of_finite (Λ)
  have : Finite ((res).obj E) := inferInstanceAs (Finite E)
  exact Module.Finite.of_finite

end DimensionGrowth.Katz
