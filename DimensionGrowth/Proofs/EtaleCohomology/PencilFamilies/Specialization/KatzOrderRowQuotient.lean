/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzOrderRowGenerators
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperCriticalTop
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityModuleUniverseLift

/-! The quotient of coefficients needed in parameter degree two comes
from an integral basis of the arithmetic character order at each precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleSpecialization EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  Deligne.smallEtaleModuleLift_preservesSheafification Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (m : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "I" => Ideal.span ({(2:O)} : Set (O))
local notation "P" => Ideal.span ({(2:ℤ_[2])} : Set ℤ_[2])
local notation "A" => characterOrderLevel ι ψ (m+1)
local notation "Zₘ" => (coefficientTower 2).obj (op m)
local notation "φ" => algebraMap ℤ_[2] (A)
local notation "A₁" => ModuleCat.of (A) (ULift.{1} (A))
local notation "res" => ModuleCat.restrictScalars.{1} (φ)
local notation "up" => ModuleCat.uliftFunctor.{1,0} ℤ_[2]

private def cyclicToOrder : (ℤ_[2] ⧸ (P)^(m+1)) →ₐ[ℤ_[2]] (A) := by
  let f := Algebra.ofId ℤ_[2] (O)
  apply Ideal.quotientMapₐ _ f
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat]

private theorem orderRowGenerators {t : Type} [Fintype t] (b : Module.Basis t ℤ_[2] (O)) :
    ∃ (inc : (up).obj (Zₘ) ⟶ (res).obj (A₁)) (p : t → ((res).obj (A₁) ⟶ (up).obj (Zₘ))) (a : t → (A)),
      ∑ i, p i ≫ inc ≫ (res).map (unitScalarMap (a i)) = 𝟙 _ := by
  let M := ModuleCat.of ℤ_[2] (A)
  let inc : (Zₘ) ⟶ M := ModuleCat.ofHom (cyclicToOrder ι ψ m).toLinearMap
  let proj (i : t) : M ⟶ (Zₘ) := ModuleCat.ofHom
    ((LinearMap.proj i).comp (orderLevelCoordinates ι ψ b (m+1)).toLinearMap)
  let a (i : t) := Ideal.Quotient.mk ((I)^(m+1)) (b i)
  let μ (i : t) : M ⟶ M := ModuleCat.ofHom ((Algebra.lmul ℤ_[2] (A)) (a i))
  have split : ∑ i, proj i ≫ inc ≫ μ i = 𝟙 M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective («I» := (I)^(m+1)) x
    rw [ModuleCat.hom_sum,LinearMap.sum_apply]
    change (∑ i, a i * (cyclicToOrder ι ψ m) (orderLevelCoordinates ι ψ b (m+1) (Ideal.Quotient.mk _ w) i)) = _
    simp only [orderLevelCoordinates_mk]
    change (∑ i, Ideal.Quotient.mk _ (b i) * Ideal.Quotient.mk _ (algebraMap ℤ_[2] (O) (b.repr w i))) = Ideal.Quotient.mk _ w
    simp_rw [mul_comm (Ideal.Quotient.mk _ (b _)),← map_mul,← Algebra.smul_def]
    rw [← map_sum,b.sum_repr]
  let eqv : (up).obj M ≃ₗ[ℤ_[2]] (res).obj (A₁) := {
    toFun := fun x ↦ x
    invFun := fun x ↦ x
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun r x ↦ ULift.ext (Algebra.smul_def r x.down)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  let e := eqv.toModuleIso
  refine ⟨(up).map inc ≫ e.hom,fun i ↦ e.inv ≫ (up).map (proj i),a,?_⟩
  have sm (i : t) : e.hom ≫ (res).map (unitScalarMap (a i)) = (up).map (μ i) ≫ e.hom := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  have term (i : t) : (e.inv ≫ (up).map (proj i)) ≫ ((up).map inc ≫ e.hom) ≫
      (res).map (unitScalarMap (a i)) = e.inv ≫ (up).map (proj i ≫ inc ≫ μ i) ≫ e.hom := by
    simp only [Category.assoc,sm,Functor.map_comp]
  simp_rw [term]
  rw [← Preadditive.comp_sum,← Preadditive.sum_comp,← (up).map_sum,split,(up).map_id,Category.id_comp,Iso.inv_hom_id]


variable {X Y : Scheme.{0}} (f : X ⟶ Y) (i : ℕ)
local notation "E" => extendCoeff Y (φ)
local notation "row" => (E).obj ((directImageTower 2 f i).obj (op m))
local notation "liftS" T:arg => sheafCompose Y.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} T)
local notation "RB" => (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} ℤ_[2] f).rightDerived i
local notation "RA" => (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (A) f).rightDerived i

/-- Surjection of sheaves on the arithmetic base before tensoring by
the specified character or pulling back to a geometric parameter line. -/
theorem cyclicOrderRow_hasQuotient :
    ∃ a : (liftS (A)).obj (row) ⟶ properCoefficientRow f (A) i, Epi a := by
  classical
  let := characterOrder_dyadicFree ι ψ
  let b := Module.Free.chooseBasis ℤ_[2] (O)
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ_[2] (O))
  obtain ⟨inc,p,s,gen⟩ := orderRowGenerators ι ψ m b
  obtain ⟨a,ea⟩ := constantRow_hasQuotient (φ) f i ((up).obj (Zₘ)) inc p s gen
  let V := (constantSheaf X.smallEtaleTopology (ModuleCat.{0} ℤ_[2])).obj (Zₘ)
  let l := (EndpointOrthogonality.moduleHigherCoefficientLift ℤ_[2] f i).app V ≪≫
    (RB).mapIso ((constantCommuteCompose X.smallEtaleTopology (up)).app (Zₘ))
  let e := liftedCoefficientExtension (φ) Y ((directImageTower 2 f i).obj (op m)) ≪≫
    (etaleModuleExtendScalars (φ) Y).mapIso l
  let h := (RA).mapIso (etaleModuleTensorUnitIso (A) X).symm ≪≫
    (Stacks.DerivedIndexing.rightDerivedIso (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (A) f) i).app (𝟙_ _)
  have : Epi (a ≫ h.hom) := epi_comp a h.hom
  exact ⟨e.hom ≫ a ≫ h.hom,epi_comp e.hom (a ≫ h.hom)⟩

section ParameterLine
open MvPolynomial MonoidalCategory
variable {K : Type} [Field K] [IsAlgClosed K] [Algebra k K] {n : ℕ}
    (Q F : Poly k (n+1)) (v : Vec k n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
    (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj
      (Stacks.ArtinSchreier.cover k (Polynomial k) Polynomial.X))
local notation "f₀" => (quadricCubic (map (algebraMap k K) Q) (map (algebraMap k K) F)
  (extendVec (algebraMap k K) v) (hq.map _) (hf.map _)).projection
local notation "g₀" => Spec.algebraMap K (Polynomial K)
local notation "u₀" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "N" => (etaleModuleInverseImage.{0,0} (A) (u₀)).obj
  (affineLineArtinSchreierSheaf k (A) (orderTraceCharacterLevel ι ψ k (m+1)) B o)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0

/-- On the base-changed original pencil and with the actual proper
cohomology sheaf as coefficient, the twisted parameter degree two is zero
at every positive character precision in sufficiently large characteristic. -/
theorem quadricCubic_properRowCompactTwo
    (large : (quadricCubic_finiteTwistedLine_uniform n).choose < ringChar k)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (J : CompactificationOf (Over.mk (g₀))) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ 2).obj ((derivedLowerShriek.{0,0} (g₀) J (A)).obj
      ((sg).obj ((properCoefficientRow (f₀) (A) i) ⊗ (N))))) := by
  let P₀ := quadricCubic Q F v hq hf
  obtain ⟨a,ea⟩ := cyclicOrderRow_hasQuotient ι ψ m P₀.projection i
  have top := (quadricCubic_finiteTwistedLine_uniform n).choose_spec k large Q F v hq hf
  exact properRowCompactTwo_of_arithmeticQuotient Q F v hq hf ι ψ B o i m J odd nt top a
/-- Once the geometric members satisfy the dimension hypotheses, it
suffices to trivialize the rows on the open at and above the threshold. -/
theorem quadricCubic_properRows_of_open
    (large : (quadricCubic_finiteTwistedLine_uniform n).choose < ringChar k)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (J : CompactificationOf (Over.mk (g₀)))
    {U : Scheme.{0}} (u : U ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion u] [Nonempty U]
    (a b : ℕ) (hb : b ≤ a)
    (geom : ∀ z : Alg K, (quadricCubic (map (algebraMap k K) Q) (map (algebraMap k K) F)
      (extendVec (algebraMap k K) v) (hq.map _) (hf.map _)).memberGeometry z a b)
    (triv : ∀ q : ℕ, a+b+1 ≤ q → ∃ T : ModuleCat.{1} (A), Module.Finite (A) T ∧
      Nonempty ((etaleModuleInverseImage.{0,0} (A) u).obj (properCoefficientRow (f₀) (A) q) ≅
        (constantSheaf U.smallEtaleTopology (ModuleCat.{1} (A))).obj T)) :
    ProperPencilRowConditions ι ψ B o (f₀) J u (m+1) (a+b+1) := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP K p := (Algebra.charP_iff k K p).mp (ringChar.charP k)
  apply properRowConditions_of_memberGeometry u _ ι ψ B o J odd m a b hb geom _ triv
  intro q _
  exact quadricCubic_properRowCompactTwo ι ψ m q Q F v hq hf B o large odd nt J
end ParameterLine

end DimensionGrowth.Katz.ProjectivePencil
