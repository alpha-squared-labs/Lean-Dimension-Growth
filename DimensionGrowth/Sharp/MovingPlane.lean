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

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneIncidence
import Mathlib.Tactic

/-! Exact endpoint. Adapted from GenericHyperplaneIncidence. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


variable {k : Type} [Field k] {n : ℕ}

abbrev Vars (n : ℕ) := Fin 2 ⊕ Fin n

def shift (x y : Vec k n) (s : k) : MvPolynomial (Vars n) k →ₐ[k] MvPolynomial (Vars n) k :=
  aeval (Sum.elim (fun i ↦ X (.inl i)) (fun j ↦ X (.inr j) +
    C s*(X (.inl 0)*C (x j) + X (.inl 1)*C (y j))))

def translateEquiv (x y : Vec k n) (s : k) : MvPolynomial (Vars n) k ≃ₐ[k] MvPolynomial (Vars n) k := by
  have inv (a : k) : (shift x y (-a)).comp (shift x y a) = AlgHom.id k (MvPolynomial (Vars n) k) := by
    ext i : 1
    cases i with
    | inl j => simp [shift]
    | inr j => simp [shift]
  exact AlgEquiv.ofAlgHom (shift x y s) (shift x y (-s)) (by simpa using inv (-s)) (inv s)

def pencil (x y : Vec k n) (F : Poly k n) : Poly (Poly k n) 2 :=
  (sumAlgEquiv k (Fin 2) (Fin n)) (translateEquiv x y 1 (rename Sum.inr F))

theorem pencil_prime (x y : Vec k n) {F : Poly k n} (irr : Irreducible F) :
    Prime (pencil x y F) := by
  let e := sumAlgEquiv k (Fin 2) (Fin n)
  let u := translateEquiv x y (1:k)
  have embedded : e (rename Sum.inr F) = C F :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr k (Fin 2) (Fin n)) F
  have pr : Prime ((rename (Sum.inr : Fin n → Vars n)) F) :=
    (MulEquiv.prime_iff e.toMulEquiv).mp (embedded ▸ (MvPolynomial.prime_C_iff (Fin 2)).mpr irr.prime)
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr ((MulEquiv.prime_iff u.toMulEquiv).mpr pr)

theorem pencil_eval {l : Type} [Field l] (ι : Poly k n →+* l) (x y : Vec k n)
    (F : Poly k n) (v : Vec l 2) :
    eval v (MvPolynomial.map ι (pencil x y F)) =
      eval (fun j ↦ ι (X j) + (v 0*ι (C (x j)) + v 1*ι (C (y j))))
        (MvPolynomial.map (ι.comp C) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [pencil,translateEquiv,shift]
  | add f g hf hg => simpa only [pencil,map_add] using congrArg₂ (·+·) hf hg
  | mul_X f i hf =>
    rw [show pencil x y (f*X i) = pencil x y f * pencil x y (X i) by simp only [pencil,map_mul]]
    rw [map_mul,map_mul,map_mul,map_mul,hf]
    congr 1
    simp [pencil,translateEquiv,shift]

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem pencil_irreducible (x y : Vec k n) {F : Poly k n} (irr : Irreducible F)
    (pos : 0 < (pencil x y F).totalDegree) :
    Irreducible (MvPolynomial.map (algebraMap (Poly k n) (FractionRing (Poly k n))) (pencil x y F)) := by
  let S := Poly k n
  let P := pencil x y F
  let T := Poly (FractionRing S) 2
  let M := (nonZeroDivisors S).map (C : S →+* Poly S 2)
  let I := Ideal.span ({P} : Set (Poly S 2))
  have np : P ≠ 0 := (pencil_prime x y irr).ne_zero
  have large : 0 < P.totalDegree := pos
  have disj : Disjoint (M : Set (Poly S 2)) (I : Set (Poly S 2)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ mem
    have nz : (C s : Poly S 2) ≠ 0 := C_ne_zero.mpr (nonZeroDivisors.coe_ne_zero ⟨s,hs⟩)
    have low := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz
    rw [totalDegree_C] at low
    omega
  have pi : I.IsPrime := (Ideal.span_singleton_prime np).mpr (pencil_prime x y irr)
  have loc := IsLocalization.isPrime_of_isPrime_disjoint M T I pi disj
  rw [show I = Ideal.span {P} from rfl,Ideal.map_span,Set.image_singleton,MvPolynomial.algebraMap_def] at loc
  have mapped := MvPolynomial.map_injective (σ:=Fin 2) (algebraMap S (FractionRing S))
    (IsFractionRing.injective S (FractionRing S))
  have nz : MvPolynomial.map (algebraMap S (FractionRing S)) P ≠ 0 := fun z ↦ np (mapped (z.trans (map_zero _).symm))
  exact ((Ideal.span_singleton_prime nz).mp loc).irreducible

end DimensionGrowth.SharpPlane
