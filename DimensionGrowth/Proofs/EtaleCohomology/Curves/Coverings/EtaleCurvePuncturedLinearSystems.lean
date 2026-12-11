/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurvePuncturedAffineChart
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveLinearSystemIncidence

/-! Scalar-valued affine points of the one-point complement and vanishing
of a moving member of a complete linear system along an ordered divisor. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain Topology TensorProduct
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open CurveMarkedIdeal

variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [IsDedekindDomain R]
  [Algebra k R] [Algebra.FiniteType k R]

/-- On an affine Dedekind curve an evaluation is determined by its kernel,
and every height-one prime has a scalar-valued evaluation. -/
def affineRationalPrimeEquiv (nf : ¬ IsField R) : (R →ₐ[k] k) ≃ HeightOneSpectrum R := by
  let prime (b : R →ₐ[k] k) : HeightOneSpectrum R :=
    ⟨RingHom.ker b.toRingHom,RingHom.ker_isPrime b.toRingHom,fun eq ↦ nf (Ring.isField_iff_maximal_bot.mpr
      (eq ▸ RingHom.ker_isMaximal_of_surjective b.toRingHom (fun a ↦ ⟨algebraMap k R a,b.commutes a⟩)))⟩
  refine Equiv.ofBijective prime ⟨?_,?_⟩
  · intro b c eq
    have same : RingHom.ker b.toRingHom = RingHom.ker c.toRingHom := congrArg HeightOneSpectrum.asIdeal eq
    ext t
    have mem : t - algebraMap k R (b t) ∈ RingHom.ker b.toRingHom := RingHom.mem_ker.mpr (by simp)
    rw [same] at mem
    symm
    exact sub_eq_zero.mp (by simpa using RingHom.mem_ker.mp mem)
  · intro p
    let K := R ⧸ p.asIdeal
    let : Field K := Ideal.Quotient.field p.asIdeal
    have : Module.Finite k K := finite_of_finite_type_of_isJacobsonRing k K
    let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K) IsAlgClosed.algebraMap_bijective_of_isIntegral
    refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k p.asIdeal),HeightOneSpectrum.ext ?_⟩
    ext r
    change e.symm (Ideal.Quotient.mk p.asIdeal r) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem]

@[simp] theorem affineRationalPrimeEquiv_asIdeal (nf : ¬ IsField R) (b : R →ₐ[k] k) :
    (affineRationalPrimeEquiv nf b).asIdeal = RingHom.ker b.toRingHom := rfl

variable {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C] [Algebra k C.functionField]
  (f : C ⟶ Spec (.of k)) [IsProper f] (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))
  (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)
  {o : closedPoints C} (U : PuncturedAffineChart (k := k) o)

/-- The actual rational points in the affine chart parameterize all closed
points of the puncture bijectively. -/
def PuncturedAffineChart.rationalPointEquiv : (U.coord →ₐ[k] k) ≃ {x : closedPoints C // x ≠ o} :=
  (affineRationalPrimeEquiv U.notField).trans U.points

variable {B ι τ : Type} [CommRing B] [Algebra k B] [IsNoetherianRing B] [Fintype ι] [Fintype τ]

include f dim regular scalars in
/-- In a fixed complete linear system the section with any family of coefficients
vanishes on an ordered divisor on the puncture exactly on a constructible set.
Every closed point, including any collision of the marks, enters with its
ordinary vanishing order. -/
theorem PuncturedAffineChart.linearSystem_incidence (N : ℕ)
    (v : τ → ordinaryDivisorSections (k := k) (N • WeilDivisor.ofPoint o))
    (coeff : τ → B) (e : ι → U.coord →ₐ[k] B) :
    ∃ S : Set (PrimeSpectrum B), IsConstructible S ∧ ∀ b : B →ₐ[k] k,
      let w : C.functionField := ∑ j, b (coeff j) • (v j).val
      let marks (i : ι) : closedPoints C := (U.rationalPointEquiv (b.comp (e i))).val
      w ≠ 0 → (parameterPoint b ∈ S ↔ ∀ x : closedPoints C, x ≠ o →
        (markMultiplicity marks x : ℤ) ≤ C.ord w x.val) := by
  classical
  let A := U.coord
  let reg (j : τ) : A := ⟨(v j).val,U.section_mem_coord f regular scalars N (v j)⟩
  let z : B ⊗[k] A := ∑ j, coeff j ⊗ₜ reg j
  have : C.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  have over : (algebraMap A C.functionField).comp (algebraMap k A) = EtaleField.functionFieldConstants f :=
    (IsScalarTower.algebraMap_eq k A C.functionField).symm.trans scalars
  let center := affinePrimeCenter f (algebraMap k A) over dim regular
  have pc (q : HeightOneSpectrum A) : center q = (U.points q).val :=
    (existsUnique_affinePrimeCenter f _ over dim regular q).unique
      (affinePrimeCenter_hasCenter f _ over dim regular q) (U.centers q)
  obtain ⟨S,hS,hh⟩ := marked_curveOrder_incidence_constructible f (algebraMap k A) over dim regular e z
  refine ⟨S,hS,?_⟩
  intro b w marks nz
  let p (i : ι) := affineRationalPrimeEquiv U.notField (b.comp (e i))
  have eval : algebraMap A C.functionField (specialize b z) = w := by
    simp [z,w,reg,Algebra.smul_def]
  have hn : specialize b z ≠ 0 := fun h ↦ nz (eval.symm.trans (h ▸ map_zero _))
  rw [hh b p (fun _ ↦ rfl) hn,eval]
  have mult (q) : markMultiplicity p q = markMultiplicity marks (U.points q).val := by
    unfold markMultiplicity
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ((Subtype.val_injective.comp U.points.injective).eq_iff).symm
  constructor
  · intro h x hx
    obtain ⟨q,eq⟩ := U.points.surjective ⟨x,hx⟩
    have hq := h q
    change (markMultiplicity p q : ℤ) ≤ C.ord w (center q).val at hq
    simpa only [mult q,pc q,eq] using hq
  · intro h q
    change (markMultiplicity p q : ℤ) ≤ C.ord w (center q).val
    rw [mult,pc]
    exact h _ (U.points q).property

end DimensionGrowth.EtaleCompactSections
