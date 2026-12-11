/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FiniteFieldGenericHyperplaneDegree
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The universal affine hyperplane incidence equation is prime before
localization. This is an explicit change of the intercept and a swap of
the slope and point coordinates. Localization gives ordinary irreducibility
over the parameter function field. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def hyperplaneIncidencePolynomial (F : Poly k (n+1)) : Poly (Poly k (n+1)) n :=
  parallelHyperplaneSlice (fun i ↦ X i.succ) (X 0) (map C F)

theorem hyperplaneIncidencePolynomial_map {l : Type} [Field l] (θ : Poly k (n+1) →+* l)
    (F : Poly k (n+1)) : map θ (hyperplaneIncidencePolynomial F) =
      parallelHyperplaneSlice (fun i ↦ θ (X i.succ)) (θ (X 0)) (map (θ.comp C) F) := by
  rw [hyperplaneIncidencePolynomial,parallelHyperplaneSlice_map,map_map]
  rfl

private abbrev HyperVars (n : ℕ) := Fin n ⊕ Fin (n+1)

private def incidenceDot : MvPolynomial (HyperVars n) k :=
  ∑ i : Fin n, X (.inr i.succ) * X (.inl i)

/-- Swap the slope and point variables and add the signed dot product to
the intercept. The negative sign gives the inverse coordinate system. -/
private def incidenceShear (s : k) : MvPolynomial (HyperVars n) k →ₐ[k] MvPolynomial (HyperVars n) k :=
  aeval (Sum.elim (fun i ↦ X (.inr i.succ))
    (Fin.cases (X (.inr 0) + C s*incidenceDot) (fun i ↦ X (.inl i))))

private theorem incidenceShear_dot (s : k) : incidenceShear s (incidenceDot (n:=n) (k:=k)) = incidenceDot := by
  simp [incidenceDot,incidenceShear,mul_comm]

private def incidenceEquiv (s : k) : MvPolynomial (HyperVars n) k ≃ₐ[k] MvPolynomial (HyperVars n) k := by
  have inv (a : k) : (incidenceShear (-a)).comp (incidenceShear a) = AlgHom.id k (MvPolynomial (HyperVars n) k) := by
    ext i : 1
    cases i with
    | inl j => simp [incidenceShear]
    | inr j =>
      cases j using Fin.cases with
      | zero =>
        simp only [AlgHom.comp_apply,AlgHom.id_apply,incidenceShear,aeval_X,Sum.elim_inr,Fin.cases_zero]
        rw [map_add,map_mul,aeval_C,aeval_X]
        change X (.inr 0) + C (-a)*incidenceDot + C a*incidenceShear (-a) incidenceDot = _
        rw [incidenceShear_dot,map_neg]
        ring
      | succ j => simp [incidenceShear]
  exact AlgEquiv.ofAlgHom (incidenceShear s) (incidenceShear (-s)) (by simpa using inv (-s)) (inv s)

/-- The incidence hypersurface is integral already over the polynomial
parameter ring, regardless of the characteristic or perfection of k. -/
theorem hyperplaneIncidencePolynomial_prime {F : Poly k (n+1)} (irr : Irreducible F) :
    Prime (hyperplaneIncidencePolynomial F) := by
  let e := sumAlgEquiv k (Fin n) (Fin (n+1))
  let u := incidenceEquiv (n:=n) (1:k)
  have embedded : e (rename Sum.inr F) = C F :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr k (Fin n) (Fin (n+1))) F
  have prime : Prime ((rename (Sum.inr : Fin (n+1) → HyperVars n)) F) :=
    (MulEquiv.prime_iff e.toMulEquiv).mp (embedded ▸ (MvPolynomial.prime_C_iff (Fin n)).mpr irr.prime)
  have form (P : Poly k (n+1)) : e (u (rename Sum.inr P)) = hyperplaneIncidencePolynomial P := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp [e,u,incidenceEquiv,incidenceShear,hyperplaneIncidencePolynomial,parallelHyperplaneSlice]
    | add f g hf hg =>
      simpa only [map_add,hyperplaneIncidencePolynomial,parallelHyperplaneSlice] using congrArg₂ (·+·) hf hg
    | mul_X f i hf =>
      rw [show hyperplaneIncidencePolynomial (f*X i) =
        hyperplaneIncidencePolynomial f * hyperplaneIncidencePolynomial (X i) by
          simp only [hyperplaneIncidencePolynomial,parallelHyperplaneSlice,map_mul]]
      simp only [map_mul,rename_X]
      change e (u (rename Sum.inr f)) * e (incidenceShear 1 (X (.inr i))) =
        hyperplaneIncidencePolynomial f * hyperplaneIncidencePolynomial (X i)
      rw [hf]
      congr 1
      cases i using Fin.cases with
      | zero => simp [incidenceShear,incidenceDot,e,hyperplaneIncidencePolynomial,parallelHyperplaneSlice]
      | succ j => simp [incidenceShear,e,hyperplaneIncidencePolynomial,parallelHyperplaneSlice]
  rw [←form F]
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr ((MulEquiv.prime_iff u.toMulEquiv).mpr prime)

def functionFieldHyperplaneSlice (F : Poly k (n+1)) : Poly (FractionRing (Poly k (n+1))) n :=
  map (algebraMap _ _) (hyperplaneIncidencePolynomial F)

theorem functionFieldHyperplaneSlice_geometric (F : Poly k (n+1)) :
    geometric (functionFieldHyperplaneSlice F) = genericHyperplaneSlice F := by
  change map _ (map _ (hyperplaneIncidencePolynomial F)) = _
  rw [map_map,hyperplaneIncidencePolynomial_map]
  rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Over the parameter field itself the generic hyperplane section of an
irreducible hypersurface is irreducible. This includes an algebraically
closed original constant field; the conclusion precedes algebraic closure
of the parameter field. -/
theorem functionFieldHyperplaneSlice_irreducible {F : Poly k ((n+1)+1)} (irr : Irreducible F) :
    Irreducible (functionFieldHyperplaneSlice F) := by
  let S := Poly k ((n+1)+1)
  let P := hyperplaneIncidencePolynomial F
  let T := Poly (FractionRing S) (n+1)
  let M := (nonZeroDivisors S).map (C : S →+* Poly S (n+1))
  let I := Ideal.span ({P} : Set (Poly S (n+1)))
  have np : P ≠ 0 := (hyperplaneIncidencePolynomial_prime irr).ne_zero
  have pos : 0 < F.totalDegree := by
    by_contra! z
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero z)
    have nc : F.coeff 0 ≠ 0 := fun h ↦ irr.ne_zero (by rw [eq,h,map_zero])
    exact irr.not_isUnit (eq ▸ (isUnit_iff_ne_zero.mpr nc).map C)
  have large : F.totalDegree ≤ P.totalDegree := by
    have eq : map (genericHyperplaneMap k (n+1)) P = genericHyperplaneSlice F := hyperplaneIncidencePolynomial_map _ F
    rw [←genericHyperplaneSlice_totalDegree F,←eq]
    exact Finset.sup_mono (support_map_subset _ _)
  have disj : Disjoint (M : Set (Poly S (n+1))) (I : Set (Poly S (n+1))) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ mem
    have nz : (C s : Poly S (n+1)) ≠ 0 := C_ne_zero.mpr (nonZeroDivisors.coe_ne_zero ⟨s,hs⟩)
    have low := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz
    rw [totalDegree_C] at low
    omega
  have pi : I.IsPrime := (Ideal.span_singleton_prime np).mpr (hyperplaneIncidencePolynomial_prime irr)
  have loc := IsLocalization.isPrime_of_isPrime_disjoint M T I pi disj
  rw [show I = Ideal.span {P} from rfl,Ideal.map_span,Set.image_singleton,MvPolynomial.algebraMap_def] at loc
  have mapped := MvPolynomial.map_injective (σ:=Fin (n+1)) (algebraMap S (FractionRing S))
    (IsFractionRing.injective S (FractionRing S))
  have nz : functionFieldHyperplaneSlice F ≠ 0 := fun z ↦ np (mapped (z.trans (map_zero _).symm))
  exact ((Ideal.span_singleton_prime nz).mp loc).irreducible

end DimensionGrowth
