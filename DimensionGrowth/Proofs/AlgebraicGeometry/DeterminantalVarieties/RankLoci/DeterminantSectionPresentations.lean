/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantHyperplaneFourier
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Original residue coordinates for split and Hermitian determinant
presentations. The section and the full matrix space can have
independently chosen coordinate frames and determinant scalars. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E]

/-- The usual matrix trace of the product of two rational Hermitian
matrices lies in the original finite field. -/
theorem hermitianProduct_trace_in_base (A B : Mat E 3) (a : frobeniusAdj (k:=k) A=A)
    (b : frobeniusAdj (k:=k) B=B) : (A*B).trace∈Set.range (algebraMap k E) := by
  let φ := (FiniteField.frobeniusAlgHom k E).toRingHom
  have conjugate (M : Mat E 3) (fixed : frobeniusAdj (k:=k) M=M) : M.map φ=Mᵀ := by
    ext i j
    exact congrFun (congrFun fixed j) i
  apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp
  change φ (A*B).trace=(A*B).trace
  have product : (A*B).map φ=A.map φ*B.map φ := by ext i j; exact φ.map_matrix_mul A B i j
  rw [AddMonoidHom.map_trace,product,conjugate A a,conjugate B b,←transpose_mul,
    trace_transpose,trace_mul_comm]

/-- Each rational matrix frequency gives a dot-product frequency in
the original coordinates, for both finite-field determinant models. -/
theorem matrixPresentation_traceFrequency {m : ℕ} (G : Poly k m) (V : Vec k m →ₗ[k] Mat E 3)
    (N : Mat E 3) (pres : matrixPresentation G V N) (degree : finrank k E=1 ∨ finrank k E=2)
    (A : Mat E 3) (fixed : finrank k E=2 → frobeniusAdj (k:=k) A=A) :
    ∃ w : Vec k m, ∀ y, algebraMap k E (dot w y)=(A*V y).trace := by
  let T : Vec k m →ₗ[k] E := {
    toFun := fun y ↦ (A*V y).trace
    map_add' := by intro x y; simp [mul_add]
    map_smul' := by intro c y; simp }
  have base (y : Vec k m) : T y∈Set.range (algebraMap k E) := by
    rcases degree with one|two
    · exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one).surjective _
    · have mem : V y∈Set.range V := ⟨y,rfl⟩
      rw [pres.2.1] at mem
      exact hermitianProduct_trace_in_base A (V y) (fixed two) (mem.1 two)
  obtain ⟨R,inv⟩ := (Algebra.linearMap k E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k E).injective)
  let f := R.comp T
  let D := dotProductEquiv k (Fin m)
  refine ⟨D.symm f,fun y ↦ ?_⟩
  change algebraMap k E (D (D.symm f) y)=T y
  rw [D.apply_symm_apply]
  change algebraMap k E (R (T y))=T y
  obtain ⟨c,eq⟩ := base y
  rw [←eq]
  exact congrArg (algebraMap k E) (DFunLike.congr_fun inv c)

/-- Embedded in any full presentation of the same rational matrix
space, the section is the kernel of its actual trace normal. The
centered determinants agree along the embedding. -/
theorem determinantPresentations_hyperplane (F : Poly k 8) (G : Poly k 9)
    (U : Vec k 8 →ₗ[k] Mat E 3) (V : Vec k 9 →ₗ[k] Mat E 3) (N : Mat E 3)
    (sectionModel : matrixPresentation F U N) (fullModel : matrixPresentation G V 0)
    (degree : finrank k E=1 ∨ finrank k E=2) :
    ∃ (I : Vec k 8 →ₗ[k] Vec k 9) (ν : Vec k 9), Function.Injective I ∧ ν≠0 ∧
      (∀ x, V (I x)=U x) ∧ I.range=(dotProductEquiv k _ ν).ker ∧
      (∀ y, algebraMap k E (dot ν y)=(N*V y).trace) ∧
      ∀ x, eval x F=0 ↔ eval (I x) G=0 := by
  obtain ⟨R,inv⟩ := V.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr fullModel.1)
  let I := R.comp U
  have inSection (x : Vec k 8) : (finrank k E=2 → frobeniusAdj (k:=k) (U x)=U x) ∧
      (N*U x).trace=0 := by
    have mem : U x∈Set.range U := ⟨x,rfl⟩
    rw [sectionModel.2.1] at mem
    exact mem
  have inFull (y : Vec k 9) : finrank k E=2 → frobeniusAdj (k:=k) (V y)=V y := by
    have mem : V y∈Set.range V := ⟨y,rfl⟩
    rw [fullModel.2.1] at mem
    exact mem.1
  have over (x : Vec k 8) : V (I x)=U x := by
    have mem : U x∈Set.range V := by
      rw [fullModel.2.1]
      exact ⟨(inSection x).1,by simp⟩
    obtain ⟨y,hy⟩ := mem
    change V (R (U x))=U x
    rw [←hy,show R (V y)=y from DFunLike.congr_fun inv y]
  have inj : Function.Injective I := fun x y eq ↦
    sectionModel.1 ((over x).symm.trans ((congrArg V eq).trans (over y)))
  obtain ⟨ν,trace⟩ := matrixPresentation_traceFrequency G V 0 fullModel degree N sectionModel.2.2.1
  have kernel : I.range=(dotProductEquiv k _ ν).ker := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      change dot ν (I x)=0
      apply (algebraMap k E).injective
      rw [map_zero,trace,over]
      exact (inSection x).2
    · intro hy
      change dot ν y=0 at hy
      have mem : V y∈Set.range U := by
        rw [sectionModel.2.1]
        exact ⟨inFull y,(trace y).symm.trans (by rw [hy,map_zero])⟩
      obtain ⟨x,eq⟩ := mem
      exact ⟨x,fullModel.1 ((over x).trans eq)⟩
  have nz : ν≠0 := by
    intro zero
    have dim := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
    rw [kernel,zero,map_zero,LinearMap.ker_zero,finrank_top,finrank_fin_fun] at dim
    contradiction
  obtain ⟨a,na,hF⟩ := sectionModel.2.2.2
  obtain ⟨b,nb,hG⟩ := fullModel.2.2.2
  refine ⟨I,ν,inj,nz,over,kernel,trace,fun x ↦ ?_⟩
  have f : eval x F=0 ↔ (U x).det=0 := by
    rw [←map_eq_zero_iff _ (algebraMap k E).injective,hF,mul_eq_zero,or_iff_right na]
  have g : eval (I x) G=0 ↔ (U x).det=0 := by
    rw [←map_eq_zero_iff _ (algebraMap k E).injective,hG,over,mul_eq_zero,or_iff_right nb]
  exact f.trans g.symm

/-- The trace normal, original hyperplane displacement, and dual line
in the correlation identity all come from the same pair of residue
presentations. -/
theorem determinantPresentations_correlationAverage (F : Poly k 8) (G : Poly k 9)
    (U : Vec k 8 →ₗ[k] Mat E 3) (V : Vec k 9 →ₗ[k] Mat E 3) (N : Mat E 3)
    (sectionModel : matrixPresentation F U N) (fullModel : matrixPresentation G V 0)
    (degree : finrank k E=1 ∨ finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    ∃ (I : Vec k 8 →ₗ[k] Vec k 9) (ν : Vec k 9), Function.Injective I ∧ ν≠0 ∧
      (∀ x, V (I x)=U x) ∧ (∀ y, algebraMap k E (dot ν y)=(N*V y).trace) ∧
      ∀ l : Vec k 8, ∃ A : Vec k 9,
        (∀ B, quotientFourierFrequency I B=l ↔ ∃ t : k, B=A+t • ν) ∧
        ∀ h, correlationFT ψ (centered F Set.univ) h l =
          (Fintype.card k : ℂ)⁻¹ * ∑ t : k, correlationFT ψ (centered G Set.univ) (I h) (A+t • ν) := by
  obtain ⟨I,ν,inj,nz,over,kernel,trace,zeros⟩ :=
    determinantPresentations_hyperplane F G U V N sectionModel fullModel degree
  exact ⟨I,ν,inj,nz,over,trace,determinantSection_correlationAverage ψ nt F G I inj ν nz kernel zeros⟩

end DimensionGrowth
