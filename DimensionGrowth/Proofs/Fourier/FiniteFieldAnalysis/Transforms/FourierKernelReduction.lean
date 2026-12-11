/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalWittKernel
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierCoefficientVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseSheafRestrictScalarsNaturality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.MatrixContinuousModuleScalarSplitting

/-! Coefficient reduction of the actual arithmetic pairing kernels. The kernel
at the lower precision is computed as a sheaf cokernel at the higher precision. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph Stacks.GroupCohomology ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 120000
section Character
variable {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S] (ρ : R →+* S)
variable (B : BigEtaleSite.{0}) (X : B.Scheme) [ConnectedSpace X.obj] (x : GeometricPoint X.obj)
local notation "G" => EtaleFundamentalGroup X.obj x
variable (χ : EtaleFundamentalGroup X.obj x →* Rˣ) (τ : EtaleFundamentalGroup X.obj x →* Sˣ)
    (u : IsOpen (χ.ker : Set (EtaleFundamentalGroup X.obj x))) (v : IsOpen (τ.ker : Set (EtaleFundamentalGroup X.obj x)))
local notation "M" => characterContinuousModule R χ u
local notation "N" => characterContinuousModule S τ v
local notation "L" A => lisseEtaleSheaf B X x A

/-- Scalar reduction of a finite character line, computed in the lisse
realization on the small étale site, including nonflat quotients. -/
def characterLineReduction (d : ℕ) (onto : Function.Surjective ρ)
    (ker : ∀ a : R, ρ a = 0 ↔ ∃ b, (d:R)*b = a)
    (comp : ∀ g : EtaleFundamentalGroup X.obj x, ρ (χ g) = τ g) :
    cokernel (d • 𝟙 ((L R).obj (M))) ≅
      (etaleModuleRestrictScalars ρ X.obj).obj ((L S).obj (N)) := by
  let N' := finiteTypeContinuousModuleRestrictScalars ρ (N)
  let h : (M).obj.obj.obj.V →ₗ[R] N'.obj.obj.obj.V :=
    { toFun := fun a ↦ ULift.up (ρ a.down)
      map_add' := fun a b ↦ ULift.ext (map_add ρ a.down b.down)
      map_smul' := fun a b ↦ ULift.ext (map_mul ρ a b.down) }
  let q : (M) ⟶ N' := finiteTypeContinuousModuleLinearHom h fun g a ↦ by
    apply ULift.ext
    change ρ ((χ g : R)*a.down) = (τ g : S)*ρ a.down
    rw [map_mul,comp]
  let t := finiteTypeContinuousModuleSMul R (M) (d:R)
  have zero : t ≫ q = 0 := by
    apply finiteTypeContinuousModule_hom_ext_apply
    intro a
    apply ULift.ext
    change ρ ((d:R)*a.down) = 0
    exact (ker _).mpr ⟨_,rfl⟩
  have surj : Function.Surjective q.hom.hom.hom.hom.hom := by
    intro a
    obtain ⟨b,hb⟩ := onto a.down
    exact ⟨ULift.up b, ULift.ext hb⟩
  have ex (a : (M).obj.obj.obj.V) (ha : q.hom.hom.hom.hom.hom a = 0) :
      ∃ b, t.hom.hom.hom.hom.hom b = a := by
    obtain ⟨b,hb⟩ := (ker a.down).mp (congrArg ULift.down ha)
    exact ⟨ULift.up b, ULift.ext hb⟩
  let hc := isColimitLisseEtaleSheafCokernelCofork (B := B) (X := X) (x := x) t q zero surj ex
  have mult : (L R).map t = d • 𝟙 ((L R).obj (M)) := by
    rw [← etaleModuleSMul_app_lisseEtaleSheaf,etaleModuleSMul_app_eq_smul_id,Nat.cast_smul_eq_nsmul]
  exact (cokernelIsoOfEq mult.symm) ≪≫ (cokernelIsCokernel _).coconePointUniqueUpToIso hc ≪≫
    (lisseEtaleSheafRestrictScalarsModuleIso B X x ρ (N)).symm

end Character

variable (B : BigEtaleSite.{0})
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "I₂" => Ideal.span ({(2:O)} : Set (O))
local notation "Rₙ" n:arg => characterOrderLevel ι ψ (n+1)

/-- Between two actual positive precisions of the original character order. -/
abbrev originalOrderReduce {r t : ℕ} (le : r ≤ t) : (Rₙ t) →+* (Rₙ r) :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ le) : (I₂)^(t+1) ≤ (I₂)^(r+1))

theorem originalOrderCharacter_reduce {r t : ℕ} (le : r ≤ t) (a : k) :
    originalOrderReduce ι ψ le (originalOrderCharacter ι ψ t a) = originalOrderCharacter ι ψ r a := by
  change originalOrderReduce ι ψ le (orderLevelMap ι ψ (t+1) (universal k (ZMod (2^(t+1))) a)) =
    orderLevelMap ι ψ (r+1) (universal k (ZMod (2^(r+1))) a)
  rw [orderLevelMap_universal,orderLevelMap_universal]
  rfl

private theorem quotient_factor_kernel {A : Type} [CommRing A] (I J : Ideal A) (inc : I ≤ J)
    (d : ℕ) (gen : J = Ideal.span ({(d:A)} : Set A)) (a : A ⧸ I) :
    Ideal.Quotient.factor inc a = 0 ↔ ∃ b, (d : A ⧸ I)*b = a := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
  have van : (d : A ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J) d, Ideal.Quotient.eq_zero_iff_mem,gen]
    exact Ideal.subset_span (Set.mem_singleton _)
  constructor
  · intro h
    change Ideal.Quotient.mk J z = 0 at h
    rw [Ideal.Quotient.eq_zero_iff_mem,gen,Ideal.mem_span_singleton] at h
    obtain ⟨b,hb⟩ := h
    refine ⟨Ideal.Quotient.mk I b, ?_⟩
    rw [hb,map_mul,map_natCast]
  · rintro ⟨b,hb⟩
    rw [← hb,map_mul,map_natCast,van,zero_mul]

private theorem reduction_kernel {r t : ℕ} (le : r ≤ t) (a : Rₙ t) :
    originalOrderReduce ι ψ le a = 0 ↔ ∃ b, ((2^(r+1) : ℕ) : Rₙ t)*b = a :=
  quotient_factor_kernel _ _ _ _ (by rw [Ideal.span_singleton_pow,Nat.cast_pow,Nat.cast_ofNat]) a

/-- At every pair of positive precisions the lower vector kernel, restricted
to the higher coefficient ring, is the cokernel of multiplication by 2^(r+1)
on the higher pairing kernel. -/
def originalOrderVectorKernelReduction (m : ℕ) {r t : ℕ} (le : r ≤ t)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X)) :
    cokernel ((2^(r+1):ℕ) • 𝟙 (fourierVectorKernel k m (Rₙ t) (originalOrderCharacter ι ψ t) B o)) ≅
      (etaleModuleRestrictScalars (originalOrderReduce ι ψ le) _).obj
        (fourierVectorKernel k m (Rₙ r) (originalOrderCharacter ι ψ r) B o) := by
  let A := specObject (Polynomial k) B (schemeSizeBelow_spec_polynomial k B)
  let χ (n : ℕ) := artinSchreierCharacter k (Polynomial k) Polynomial.X (originalOrderCharacter ι ψ n) (affineLineOrigin k) o
  let u (n : ℕ) := isOpen_ker_artinSchreierCharacter k (Polynomial k) Polynomial.X (Rₙ n)
    (originalOrderCharacter ι ψ n) (affineLineOrigin k) o
  let f := originalOrderReduce ι ψ le
  have cmp (g) : f (χ t g) = χ r g := by
    simp only [χ,artinSchreierCharacter_apply]
    exact originalOrderCharacter_reduce ι ψ le _
  let e := characterLineReduction f B A (affineLineOrigin k) (χ t) (χ r) (u t) (u r)
    (2^(r+1)) (Ideal.Quotient.factor_surjective _) (reduction_kernel ι ψ le) cmp
  let T := etaleModuleInverseImage.{0,0} (Rₙ t) (fourierVectorPairing k m)
  have := etaleModuleInverseImage_preservesFiniteColimits.{0,0} (Rₙ t) (fourierVectorPairing k m)
  have : T.Additive := etaleModuleInverseImage_additive _ _
  let H := affineLineArtinSchreierSheaf k (Rₙ t) (originalOrderCharacter ι ψ t) B o
  have eq : T.map ((2^(r+1):ℕ) • 𝟙 H) = (2^(r+1):ℕ) • 𝟙 (T.obj H) := by rw [Functor.map_nsmul,T.map_id]
  exact cokernelIsoOfEq eq.symm ≪≫ (PreservesCokernel.iso T _).symm ≪≫ T.mapIso e ≪≫
    (etaleModuleInverseImageRestrictScalars f (fourierVectorPairing k m)).app _

end DimensionGrowth.Fourier
