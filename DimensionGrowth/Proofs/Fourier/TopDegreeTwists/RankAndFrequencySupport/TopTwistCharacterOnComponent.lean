/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistPhase
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCharacterSwan
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericGermDetection

/-! For the original character of the full residue field, irreducibility
of the degree-p trace quotient gives a nonidentity scalar on the actual
geometric generic stalk. Hence its sheaf has no quotient in a constant
module on any integral affine chart with the same function field. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
open scoped Classical IntermediateField
namespace DimensionGrowth
open ArtinSchreierTwist ArtinSchreierInfinity EtaleCompactSections

private theorem noRoot_of_irreducible {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {u : F} (irr : Irreducible (X^p-X-C u : F[X])) (s : F) : s^p-s≠u := by
  intro wrong
  have root : aeval s (X^p-X-C u : F[X])=0 := by simp [wrong]
  have mon : (X^p-X-C u : F[X]).Monic := by
    have low : (X+C u : F[X]).degree < ↑p := by rw [degree_X_add_C];exact_mod_cast (Fact.out : p.Prime).one_lt
    convert monic_X_pow_sub low using 1;ring
  have eq := minpoly.eq_of_irreducible_of_monic irr root mon
  have degree := congrArg Polynomial.natDegree eq
  rw [natDegree_sub_C,natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt,show minpoly F s=X-C s from minpoly.eq_X_sub_C (B:=F) (a:=s),natDegree_X_sub_C] at degree
  exact (Fact.out : p.Prime).ne_one degree

/-- A nontrivial trace quotient for each nonzero scalar suffices for
every original character, even if its restriction to the prime field is
trivial. The ambient normal field can in particular be an algebraic closure. -/
theorem topTwistCharacter_generic_ne_one {k F Ω L : Type} [Field k] [Fintype k] [Field F]
    [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [Normal F Ω]
    [Field L] {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (r : F)
    (irr : ∀ h : k,h≠0 → Irreducible (X^p-X-C (algebraMap k F h*r) : F[X]))
    (ψ : AddChar k L) (nt : ψ≠1) {z : Ω} (root : z^Fintype.card k-z=algebraMap F Ω r) :
    ArtinSchreierTwist.character ψ root≠1 := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨θ,h,nθ,nh,factor⟩ := finiteField_trace_factor (p:=p) ψ nt
  let u := algebraMap k F h*r
  let y := traceRoot p h z
  let B := F⟮y⟯
  let s : B := IntermediateField.AdjoinSimple.gen F y
  have big : y^p-y=algebraMap F Ω u := traceRoot_equation h root
  have small : s^p-s=algebraMap F B u := Subtype.ext big
  have gen : F⟮s⟯=⊤ := by
    apply IntermediateField.map_injective B.val
    rw [IntermediateField.adjoin_map,Set.image_singleton,IntermediateField.map_top,IntermediateField.fieldRange_val]
    rfl
  have split := TauCeti.ArtinSchreier.isSplittingField small gen
  let : FiniteDimensional F B := IsSplittingField.finiteDimensional B (X^p-X-C u)
  have gal := TauCeti.ArtinSchreier.isGalois small gen
  let norm : Normal F B := inferInstance
  have finiteNontriv := primeCharacter_ne_one small gen (noRoot_of_irreducible (irr h nh)) θ nθ
  have onto := AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=B) Ω
  have pull : ArtinSchreierTwist.character ψ root=(primeCharacter θ small).comp (restriction B norm) :=
    (character_traceRoot_of_factor ψ θ h factor root).trans (primeCharacter_restriction θ B norm s big small)
  rw [pull]
  intro one
  apply finiteNontriv
  apply MonoidHom.ext
  intro g
  obtain ⟨σ,rfl⟩ := onto g
  exact DFunLike.congr_fun one σ

private theorem topTwist_zero_of_fixed {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    {c : L} (nc : c≠1) {x : M} (fixed : c • x=x) : x=0 := by
  have h : (c-1) • x=0 := by rw [sub_smul,one_smul,fixed,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr nc)

/-- The actual map of sheaves on the integral affine scheme vanishes.
The only phase condition is checked on the indicated generic field. -/
theorem topTwistCharacter_toConstant_zero {k A F L : Type} [Field k] [Fintype k]
    [CommRing A] [IsDomain A] [Algebra k A] [Field F] [Algebra k F] [Field L]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (f : A →ₐ[k] F) (inj : Function.Injective f) (r : A)
    (irr : ∀ h : k,h≠0 → Irreducible (X^p-X-C (algebraMap k F h*f r) : F[X]))
    (ψ : AddChar k L) (nt : ψ≠1) (N : ModuleCat.{0} L)
    (u : characterSheaf r (finiteEtale_fibre k A r).1 ψ ⟶
      (constantSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat L)).obj N) : u=0 := by
  let Ω := AlgebraicClosure F
  let q := Spec.map (CommRingCat.ofHom ((algebraMap F Ω).comp f.toRingHom))
  let Φ := Scheme.pointSmallEtale q
  let T := characterSheaf r (finiteEtale_fibre k A r).1 ψ
  have gen : IsGenericPoint (q default) Set.univ := by
    have eq : q default=genericPoint (Spec (.of A)) := by
      rw [genericPoint_eq_bot_of_affine]
      apply PrimeSpectrum.ext
      exact Ideal.comap_bot_of_injective _ ((algebraMap F Ω).injective.comp inj)
    rw [eq];exact genericPoint_spec _
  obtain ⟨z,root⟩ := exists_root k Ω (algebraMap F Ω (f r))
  have non := topTwistCharacter_generic_ne_one (p:=p) (f r) irr ψ nt root
  obtain ⟨g,hg⟩ : ∃ g,ArtinSchreierTwist.character ψ root g≠1 := by
    by_contra! trivial
    exact non (MonoidHom.ext trivial)
  have cne : (ArtinSchreierTwist.character ψ root g : L)≠1 := fun eq ↦ hg (Units.ext eq)
  apply genericStalkMap_injective q gen T _ (P:=fun _ ↦ True) (Sheaf.isLocallyConstantIn_constantSheaf trivial)
  change Φ.sheafFiber.map u=Φ.sheafFiber.map 0
  rw [Functor.map_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Φ.sheafFiber.map u x=0
  apply (constantModuleGerm q N).toLinearEquiv.injective
  rw [map_zero]
  have fixed := globalFunctionalGerm_fixed T q u (AffineEtaleStalk.pointMap f.toRingHom g) x
  have scalar := characterSheaf_galois_smul r (finiteEtale_fibre k A r).1 ψ f.toRingHom f.commutes ⟨z,root⟩ g x
  rw [show (AffineEtaleStalk.pointMap f.toRingHom g).sheafFiber.app T x=_ from scalar,map_smul,map_smul] at fixed
  exact topTwist_zero_of_fixed cne fixed

end DimensionGrowth
