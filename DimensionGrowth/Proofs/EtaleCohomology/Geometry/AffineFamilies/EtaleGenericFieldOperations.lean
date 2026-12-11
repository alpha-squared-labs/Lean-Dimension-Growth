/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticEtaleGenericDescent
public import Mathlib.RingTheory.Etale.Field

/-! Operations on the field-valued points of finite étale algebras. At
the generic fibre one evaluates on each residue field of the source of the
scheme morphism. Normality then extends its algebra map over the base. -/

public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.EllipticHalving

variable {F B C : Type} [CommRing F] [CommRing B] [CommRing C] [Algebra F B] [Algebra F C]
  [IsArtinianRing C] [IsReduced C]

/-- A field-natural operation on points of a finite reduced algebra is
induced by exactly one algebra homomorphism, also for disconnected spectra. -/
theorem fieldOperation_unique
    (v : ∀ (L : Type) [Field L] [Algebra F L], (C →ₐ[F] L) → (B →ₐ[F] L))
    (natural : ∀ {L M : Type} [Field L] [Field M] [Algebra F L] [Algebra F M]
      (g : L →ₐ[F] M) (x : C →ₐ[F] L), v M (g.comp x) = g.comp (v L x)) :
    ∃! f : B →ₐ[F] C, ∀ (L : Type) [Field L] [Algebra F L] (x : C →ₐ[F] L), x.comp f = v L x := by
  let Q (p : MaximalSpectrum C) := C ⧸ p.asIdeal
  let (p : MaximalSpectrum C) : Field (Q p) := Ideal.Quotient.field p.asIdeal
  let (p : MaximalSpectrum C) : Algebra F (Q p) := inferInstanceAs (Algebra F (C ⧸ p.asIdeal))
  let q (p : MaximalSpectrum C) := Ideal.Quotient.mkₐ F p.asIdeal
  let e := (IsArtinianRing.equivPi C).restrictScalars F
  let f := e.symm.toAlgHom.comp (AlgHom.pi fun p ↦ v (Q p) (q p))
  have coordinates (p : MaximalSpectrum C) : (q p).comp f = v (Q p) (q p) := by
    apply AlgHom.ext
    intro b
    exact congrFun (e.apply_symm_apply (fun i ↦ v (Q i) (q i) b)) p
  refine ⟨f, fun L _ _ x ↦ ?_, fun g hg ↦ ?_⟩
  · have : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime _
    let p : MaximalSpectrum C := ⟨RingHom.ker x.toRingHom, IsArtinianRing.isMaximal_of_isPrime _⟩
    let j := Ideal.Quotient.liftₐ p.asIdeal x (fun _ h ↦ h)
    have factor : j.comp (q p) = x := Ideal.Quotient.liftₐ_comp ..
    calc
      x.comp f = j.comp ((q p).comp f) := congrArg (fun h : C →ₐ[F] L ↦ h.comp f) factor.symm
      _ = j.comp (v (Q p) (q p)) := congrArg j.comp (coordinates p)
      _ = v L x := (natural j (q p)).symm.trans (congrArg (v L) factor)
  · apply AlgHom.ext
    intro b
    apply e.injective
    funext p
    exact DFunLike.congr_fun ((hg (Q p) (q p)).trans (coordinates p).symm) b

section Normal
variable {R K : Type} [CommRing R] [Field K] [Algebra R K] [IsIntegrallyClosedIn R K]
  {A D : Type} [CommRing A] [CommRing D] [Algebra R A] [Algebra R D]
  [Algebra.IsIntegral R A] [Algebra.Etale R D] [Module.Finite R D]

/-- An operation specified on all generic field-valued points extends
uniquely to the original normal base. The defining equality can be used
for checking compositions and the group axioms. -/
theorem genericFieldOperation_unique
    (v : ∀ (L : Type) [Field L] [Algebra R L], (D →ₐ[R] L) → (A →ₐ[R] L))
    (natural : ∀ {L M : Type} [Field L] [Field M] [Algebra R L] [Algebra R M]
      (g : L →ₐ[R] M) (x : D →ₐ[R] L), v M (g.comp x) = g.comp (v L x)) :
    ∃! f : A →ₐ[R] D, ∀ (L : Type) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      (x : D →ₐ[R] L), x.comp f = v L x := by
  let S := K ⊗[R] D
  have : IsArtinianRing S := IsArtinianRing.of_finite K (K ⊗[R] D)
  have : IsReduced S := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[R] D)
  let j : D →ₐ[R] S := Algebra.TensorProduct.includeRight
  let l : K →ₐ[R] S := Algebra.TensorProduct.includeLeft
  obtain ⟨u,eval,unique⟩ := fieldOperation_unique (fun L _ _ (x : S →ₐ[R] L) ↦ v L (x.comp j))
    (fun g x ↦ natural g (x.comp j))
  let h := (Algebra.TensorProduct.liftEquivRight R K A S) u
  obtain ⟨f,hf⟩ := (genericHom_bijective (R := R) (F := K) (B := A) (C := D)).surjective h
  have jf : j.comp f = u := by
    apply AlgHom.ext
    intro a
    calc
      _ = (Algebra.TensorProduct.map (AlgHom.id K K) f : K ⊗[R] A →ₐ[K] K ⊗[R] D) (1 ⊗ₜ[R] a) := rfl
      _ = h (1 ⊗ₜ[R] a) := congrArg (fun w : K ⊗[R] A →ₐ[K] S ↦ w (1 ⊗ₜ[R] a)) hf
      _ = u a := by simp [h,Algebra.TensorProduct.liftEquivRight]
  refine ⟨f, fun L _ _ _ _ x ↦ ?_, fun g hg ↦ ?_⟩
  · let y := ((Algebra.TensorProduct.liftEquivRight R K D L) x).restrictScalars R
    have factor : y.comp j = x := (Algebra.TensorProduct.liftEquivRight R K D L).symm_apply_apply x
    exact (congrArg (fun z : D →ₐ[R] L ↦ z.comp f) factor.symm).trans
      ((congrArg y.comp jf).trans ((eval L y).trans (congrArg (v L) factor)))
  · have jg : j.comp g = u := unique _ (by
      intro L _ _ y
      let q := y.comp l
      let : Algebra K L := q.toRingHom.toAlgebra
      let : IsScalarTower R K L := .of_algebraMap_eq' q.comp_algebraMap.symm
      exact hg L (y.comp j))
    have inj : Function.Injective j := Algebra.TensorProduct.includeRight_injective
      (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn R K)).1
    exact AlgHom.ext fun a ↦ inj (DFunLike.congr_fun (jg.trans jf.symm) a)

end Normal
end DimensionGrowth.EllipticHalving
