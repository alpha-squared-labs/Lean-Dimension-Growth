/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilGlobalDualForms
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualCompatibility
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericGermDetection
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCharacterFlat

/-! The integral module of compatible ordinary global functionals on the
twisted elliptic sheaves. Evaluation on a single geometric generic stalk
detects the whole sheaf map at each level. The integral realization is
therefore faithful, and its nontrivial character summands vanish. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Module Opposite
open scoped Classical WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)]
  (m d e : K) (f : FixedSquareEllipticOpen.Ring m d e →+* RatFunc K)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) =
    eval₂RingHom (algebraMap K (RatFunc K)) RatFunc.X)
  {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
local notation "F₀" => RatFunc K
local notation "Ω₀" => GenericPoint K
local notation "𝒮" => Spec (CommRingCat.of (FixedSquareEllipticOpen.Ring m d e))
local notation "q" => Spec.map (CommRingCat.ofHom (RingHom.comp (algebraMap F₀ Ω₀) f))
local notation "Φ" => Scheme.pointSmallEtale q
local notation "b" => evaluationCompatibleBases (Ω := Ω₀) m d e RatFunc.X f over
local notation "M" => coherentDualGerms m d e RatFunc.X f over root b
local notation "D" n => torsionTwistedDual m d e n k
local notation "R" n => ZMod (2^n)
local notation "N" n => ModuleCat.of (R n) (R n)
local notation "Λ" => Integral k
local notation "L" n => levelOrdinaryDualForm (k := k) m d e n
local notation "valueAt" => evaluateOrdinaryDualForm m d e f over root
local notation "ordinary" => ordinaryDualValue m d e f over root
set_option quotPrecheck false in
local notation "res" n => ModuleCat.restrictScalars.{0} (algebraMap (R n) (Level k n))

include over in
/-- Evaluation at the indeterminate, followed by the separable closure,
lies over the generic point of the smooth discriminant open. -/
theorem pencilPoint_isGeneric : IsGenericPoint (q default) Set.univ := by
  have eq : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) = algebraMap K[X] F₀ := by
    rw [over]
    ext
    · simp
    · simp [RatFunc.algebraMap_X]
  have hf : Function.Injective f := by
    apply IsLocalization.injective_of_map_algebraMap_zero («M» := Submonoid.powers (fixedSquareDiscriminant m d e))
      (FixedSquareEllipticOpen.Ring m d e) f
    intro x hx
    have hx' : algebraMap K[X] F₀ x = 0 := (DFunLike.congr_fun eq x).symm.trans hx
    rw [(IsFractionRing.injective K[X] F₀) (hx'.trans (map_zero _).symm),map_zero]
  have atGeneric : q default = genericPoint 𝒮 := by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ ((algebraMap F₀ Ω₀).injective.comp hf)
  rw [atGeneric]
  exact genericPoint_spec _

private theorem liftGroupCoefficient (n : ℕ) (x : Level k n) : ∃ a : Λ, modPow k n a = x := by
  let a : Λ := .ofCoeff (Finsupp.equivFunOnFinite.symm (fun g ↦ ((x.coeff g).val : ℤ_[2])))
  refine ⟨a,?_⟩
  ext g
  change PadicInt.toZModPow n (((x.coeff g).val : ℤ_[2])) = _
  simp

private theorem liftFiniteDual {P : Type} [AddCommGroup P] (basis : CompatibleTateBases P)
    (n : ℕ) (y : FiniteTateFunctional k P n) : ∃ ℓ, reduceTateFunctional basis ℓ n = y := by
  choose a ha using fun i ↦ liftGroupCoefficient n (y ((basis.level n) i))
  refine ⟨basis.integral.constr ℤ_[2] a, (basis.level n).ext fun i ↦ ?_⟩
  rw [← basis.project,reduceTateFunctional_evaluate,basis.project]
  exact (congrArg (modPow k n) (basis.integral.constr_basis _ _ i)).trans (ha i)

/-- Every germ of the finite twisted dual lifts to a coherent integral
germ. Both values on the finite torsion basis lift in the group ring. -/
theorem genericDualGerms_level_surjective (n : ℕ) :
    Function.Surjective (fun v : M ↦ v.val n) := by
  intro x
  let : DecidableEq Ω₀ := Classical.typeDecidableEq _
  let C := torsionTwistedDualStalk m d e n RatFunc.X f over root
  obtain ⟨ℓ,hl⟩ := liftFiniteDual b n (C x)
  exact ⟨integralGermEquiv m d e RatFunc.X f over root b ℓ,
    C.injective ((integralFunctionalGerm_value m d e RatFunc.X f over root b n ℓ).trans hl)⟩

private theorem value_identity_coeff (n : ℕ) (a : L n) (v : M) :
    (valueAt n a v : Level k n).coeff 1 = ordinary n a v := by
  simpa only [inv_one, map_one, one_smul] using
    evaluateOrdinaryDualForm_coeff m d e f over root n a v 1

/-- A finite ordinary global sheaf map is determined by its group-ring
pairing with coherent germs at the chosen geometric generic point. -/
theorem evaluateOrdinaryDualForm_injective (n : ℕ) : Function.Injective (valueAt n) := by
  intro a a' eq
  let A := (sheafCompose (Scheme.smallEtaleTopology 𝒮) (res n)).obj (D n)
  let B := (constantSheaf (Scheme.smallEtaleTopology 𝒮) (ModuleCat.{0} (R n))).obj (N n)
  apply genericStalkMap_injective q (pencilPoint_isGeneric m d e f over) A B
    (P := fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  let s := ((Φ).sheafFiberCompIso (res n)).app (D n)
  let c := constantModuleGerm q (N n)
  apply c.toLinearEquiv.injective
  obtain ⟨v,hv⟩ := genericDualGerms_level_surjective m d e f over root n (s.hom y)
  have hv' : s.inv (v.val n) = y := (congrArg s.inv hv).trans (s.hom_inv_id_apply y)
  have same : ordinary n a v = ordinary n a' v :=
    (value_identity_coeff m d e f over root n a v).symm.trans
      ((congrArg (fun w : Level k n ↦ w.coeff 1) (DFunLike.congr_fun eq v)).trans
        (value_identity_coeff m d e f over root n a' v))
  change c.hom ((Φ).sheafFiber.map a (s.inv (v.val n))) =
    c.hom ((Φ).sheafFiber.map a' (s.inv (v.val n))) at same
  rwa [hv'] at same

theorem evaluateOrdinaryDualForm_add (n : ℕ) (a a' : L n) (v : M) :
    (valueAt n (a+a') v : Level k n) = valueAt n a v + valueAt n a' v := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  change (valueAt n (a+a') v : Level k n).coeff g = (valueAt n a v : Level k n).coeff g +
    (valueAt n a' v : Level k n).coeff g
  simp only [evaluateOrdinaryDualForm_coeff]
  exact scalarDualGerm_add (D n) q a a' _

theorem evaluateOrdinaryDualForm_zero (n : ℕ) (v : M) : (valueAt n 0 v : Level k n) = 0 := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  rw [evaluateOrdinaryDualForm_coeff]
  exact scalarDualGerm_zero (D n) q _

/-- The integral group ring acts on a genuine ordinary global functional
by precomposition with the corresponding scalar endomorphism of the
original group-ring sheaf. -/
def scaleOrdinaryDualForm (n : ℕ) (r : Λ) (a : L n) : L n :=
  (sheafCompose (Scheme.smallEtaleTopology 𝒮) (res n)).map (modPow k n r • 𝟙 (D n)) ≫ a

theorem evaluateOrdinaryDualForm_scale (n : ℕ) (r : Λ) (a : L n) (v : M) :
    valueAt n (scaleOrdinaryDualForm m d e n r a) v = valueAt n a (r • v) := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  rw [evaluateOrdinaryDualForm_coeff, evaluateOrdinaryDualForm_coeff]
  let g' := MonoidAlgebra.of ℤ_[2] (Multiplicative k) g⁻¹
  change scalarDualGerm (D n) q (_ ≫ a) ((g' • v).val n) = scalarDualGerm (D n) q a ((g' • r • v).val n)
  exact (scalarDualGerm_precomp (D n) q a (modPow k n r • 𝟙 (D n)) ((g' • v).val n)).trans
    (congrArg (scalarDualGerm (D n) q a) ((moduleGerm_smul_identity (D n) q (modPow k n r) _).trans
      (congrArg (fun w : M ↦ w.val n) (smul_comm r g' v))))

/-- A small realization of the integral ordinary dual global sections.
Membership requires a genuine global sheaf morphism at every finite
precision, realizing the reductions of the same integral form. -/
def integralOrdinaryDualSections : Submodule Λ (M →ₗ[Λ] Λ) where
  carrier := {ℓ | ∀ n, ∃ a : L n, ∀ v, modPow k n (ℓ v) = valueAt n a v}
  zero_mem' := fun n ↦ ⟨0, fun v ↦ (map_zero (modPow k n)).trans
    (evaluateOrdinaryDualForm_zero m d e f over root n v).symm⟩
  add_mem' := by
    intro x y hx hy n
    obtain ⟨a,ha⟩ := hx n
    obtain ⟨a',ha'⟩ := hy n
    refine ⟨a+a', fun v ↦ ?_⟩
    change modPow k n (x v + y v) = _
    exact ((modPow k n).map_add _ _).trans ((congrArg₂ (fun s t : Level k n ↦ s+t) (ha v) (ha' v)).trans
      (evaluateOrdinaryDualForm_add m d e f over root n a a' v).symm)
  smul_mem' := by
    intro r x hx n
    obtain ⟨a,ha⟩ := hx n
    refine ⟨scaleOrdinaryDualForm m d e n r a, fun v ↦ ?_⟩
    exact (congrArg (modPow k n) (x.map_smul r v).symm).trans
      ((ha (r • v)).trans (evaluateOrdinaryDualForm_scale m d e f over root n r a v).symm)

local notation "S₀" => integralOrdinaryDualSections m d e f over root

/-- A family of actual ordinary global sheaf maps whose values reduce
compatibly on coherent geometric generic germs. -/
def OrdinaryDualFamily :=
  {a : ∀ n, L n // ∀ i j (ij : i ≤ j) (v : M),
    ZMod.castHom (pow_dvd_pow 2 ij) (R i) (ordinary j (a j) v) = ordinary i (a i) v}

local notation "A₀" => OrdinaryDualFamily m d e f over root

private theorem compatible_of_realization (ℓ : M →ₗ[Λ] Λ) (a : ∀ n, L n)
    (value : ∀ n v, modPow k n (ℓ v) = valueAt n (a n) v) :
    ∀ i j (ij : i ≤ j) (v : M),
      ZMod.castHom (pow_dvd_pow 2 ij) (R i) (ordinary j (a j) v) = ordinary i (a i) v := by
  intro i j ij v
  let r := ZMod.castHom (pow_dvd_pow 2 ij) (R i)
  have h : reduce k ij (valueAt j (a j) v) = valueAt i (a i) v :=
    (congrArg (reduce k ij) (value j v).symm).trans
      ((DFunLike.congr_fun (reduce_comp_modPow k ij) (ℓ v)).trans (value i v))
  exact (congrArg r (value_identity_coeff m d e f over root j (a j) v).symm).trans
    ((MonoidAlgebra.coeff_mapRingHom r (valueAt j (a j) v : Level k j) 1).symm.trans
      ((congrArg (fun w : Level k i ↦ w.coeff 1) h).trans (value_identity_coeff m d e f over root i (a i) v)))

/-- Lift a compatible family of global ordinary sheaf maps to its
integral group-ring pairing. -/
def ordinaryDualFamilyRealization (a : A₀) : S₀ := by
  let h := coherentOrdinaryDualForms_lift m d e f over root a.val a.property
  exact ⟨h.choose,fun n ↦ ⟨a.val n,h.choose_spec.1 n⟩⟩

theorem ordinaryDualFamilyRealization_value (a : A₀) (n : ℕ) (v : M) :
    modPow k n ((ordinaryDualFamilyRealization m d e f over root a).val v) = valueAt n (a.val n) v :=
  (coherentOrdinaryDualForms_lift m d e f over root a.val a.property).choose_spec.1 n v

/-- The small integral realization parametrizes exactly the compatible
families of actual global sheaf maps. In particular, distinct global
maps cannot become identified by the use of generic germs. -/
theorem ordinaryDualFamilyRealization_bijective :
    Function.Bijective (ordinaryDualFamilyRealization m d e f over root) := by
  constructor
  · intro a a' h
    apply Subtype.ext
    funext n
    apply evaluateOrdinaryDualForm_injective m d e f over root n
    apply LinearMap.ext
    intro v
    exact (ordinaryDualFamilyRealization_value m d e f over root a n v).symm.trans
      ((congrArg (fun ℓ : S₀ ↦ modPow k n (ℓ.val v)) h).trans
        (ordinaryDualFamilyRealization_value m d e f over root a' n v))
  · intro ℓ
    choose a ha using ℓ.property
    let family : A₀ := ⟨a,compatible_of_realization m d e f over root ℓ.val a ha⟩
    refine ⟨family, Subtype.ext (LinearMap.ext fun v ↦ modPow_ext k fun n ↦ ?_)⟩
    exact (ordinaryDualFamilyRealization_value m d e f over root family n v).trans (ha n v).symm

/-- Over the chosen base of characteristic greater than three, the
actual integral ordinary global functionals have zero scalar extension
along every nontrivial character of the original finite field. -/
theorem integralOrdinaryDualSections_specialize_zero {p : ℕ} [Fact p.Prime] [CharP k p]
    [Algebra (ZMod p) k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (large : 3 < p) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (ModuleCat.of Λ S₀)) := by
  let : DecidableEq Ω₀ := Classical.typeDecidableEq _
  let basis := b
  let β := (Pi.basisFun Λ (Fin 2)).map ((basis.integral.constr (M' := Λ) Λ).trans
    (integralGermEquiv m d e RatFunc.X f over root b))
  apply specialize_zero_of_dual_coordinates k ι ψ β (S₀).subtype Subtype.val_injective
  intro ℓ v
  obtain ⟨a,rfl⟩ := (ordinaryDualFamilyRealization_bijective m d e f over root).surjective ℓ
  obtain ⟨x,⟨hx,hzero⟩,_⟩ := coherentOrdinaryDualForms_specialize_zero m d e f over root ι ψ large nt
    a.val a.property
  apply (congrArg (specialize k ι ψ) ?_).trans (hzero v)
  exact modPow_ext k fun n ↦ (ordinaryDualFamilyRealization_value m d e f over root a n v).trans (hx n v).symm

end DimensionGrowth.FixedSquareEllipticOpen
