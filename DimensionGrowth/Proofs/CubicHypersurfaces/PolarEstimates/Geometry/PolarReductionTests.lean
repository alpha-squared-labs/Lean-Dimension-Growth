/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreJumpSpecialization
public import DimensionGrowth.Statements.Polars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! Specialization tests for the original Hessian rank strata and the
parameter loci of large singular fibres of the cubic polar. All tests
are chosen over the coefficient ring before the residue field. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {R : Type} [CommRing R] {a b n : ℕ}

private theorem minorEquations (M : Matrix (Fin a) (Fin b) (Poly R n)) (r : ℕ) :
    ∃ (s : ℕ) (G : Fin s → Poly R n), ∀ (k : Type) [Field k] (φ : R →+* k) (x : Vec k n),
      (∀ i, eval₂ φ x (G i)=0) ↔ (M.map (eval₂Hom φ x)).rank<r := by
  let I := (Fin r ↪ Fin a) × (Fin r ↪ Fin b)
  let e := Fintype.equivFin I
  let G (i : Fin (Fintype.card I)) := (M.submatrix (e.symm i).1 (e.symm i).2).det
  refine ⟨_,G,?_⟩
  intro k _ φ x
  rw [←not_le,flagFrame_rank_iff_minor]
  have evalMinor (i) : eval₂ φ x (G i)=((M.map (eval₂Hom φ x)).submatrix (e.symm i).1 (e.symm i).2).det :=
    (eval₂Hom φ x).map_det_submatrix M _ _
  constructor
  · rintro all ⟨p,q,nz⟩
    have zero := (evalMinor (e (p,q))).symm.trans (all _)
    exact nz (by simpa only [e.symm_apply_apply] using zero)
  · intro low i
    rw [evalMinor]
    by_contra nz
    exact low ⟨(e.symm i).1,(e.symm i).2,nz⟩

/-- Compare the original rank-at-most-r loci with or without the cubic
equation by using its actual Hessian minors in both fields. -/
theorem hessianCut_reductionTests (F : Poly R n) (r : ℕ) (cut : Bool) :
    ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ t∈T, φ t=0 ↔ ψ t=0) →
      affineDim {h | (cut=true → eval h (map φ F)=0) ∧ (hessian (map φ F) h).rank≤r} =
      affineDim {h | (cut=true → eval h (map ψ F)=0) ∧ (hessian (map ψ F) h).rank≤r} := by
  let M : Mat (Poly R n) n := .of fun i j ↦ pderiv i (pderiv j F)
  obtain ⟨s,G,rank⟩ := minorEquations M (r+1)
  let J : Fin (s+1) → Poly R n := Fin.cons (if cut then F else 0) G
  obtain ⟨T,keep⟩ := chartAffineDim_reductionTests 1 J
  have realize {k : Type} [Field k] (φ : R →+* k) (h : Vec k n) :
      ((∀ i, eval₂ φ h (J i)=0) ∧ eval₂ φ h (1 : Poly R n)≠0) ↔
        (cut=true → eval h (map φ F)=0) ∧ (hessian (map φ F) h).rank≤r := by
    have eq : M.map (eval₂Hom φ h)=hessian (map φ F) h := by
      ext i j
      simp [M,hessian,pderiv_map,eval_map]
    have minors := rank k φ h
    rw [eq,Nat.lt_succ_iff] at minors
    cases cut <;> simp [J,Fin.forall_fin_succ,minors,eval_map]
  refine ⟨T,?_⟩
  intro k l _ _ _ _ φ ψ same
  simpa only [realize] using keep k l φ ψ same

private theorem singularSystemEquations (P : Fin a → Poly R n) :
    ∃ (s : ℕ) (G : Fin s → Poly R n), ∀ (k : Type) [Field k] (φ : R →+* k),
      {x | (∀ i, eval₂ φ x (G i)=0) ∧ eval₂ φ x (1 : Poly R n)≠0} =
      singularCI (fun i ↦ map φ (P i)) := by
  let M : Matrix (Fin a) (Fin n) (Poly R n) := .of fun i j ↦ pderiv j (P i)
  obtain ⟨s,G,rank⟩ := minorEquations M a
  refine ⟨a+s,Fin.append P G,?_⟩
  intro k _ φ
  ext x
  have eq : M.map (eval₂Hom φ x)=jacobian (fun i ↦ map φ (P i)) x := by
    ext i j
    simp [M,jacobian,pderiv_map,eval_map]
  have minors := rank k φ x
  rw [eq] at minors
  simp [Fin.forall_fin_add,minors,singularCI,eval_map]

/-- Equations for the actual geometric singular fibre, over the ring
of polynomials in the displacement. -/
theorem polarInfinity_equations (F : Poly R n) :
    ∃ (s : ℕ) (G : Fin s → Poly (Poly R n) n), ∀ (k : Type) [Field k] (φ : R →+* k)
      (h : Vec k n), chartFibreAt φ h 1 G = polarInfinity (map φ F) h := by
  let L : Poly (Poly R n) n := map C F
  let D : Poly (Poly R n) n := ∑ i, C (X i) * map C (pderiv i F)
  obtain ⟨s,G,eqs⟩ := singularSystemEquations (![D,L] : Fin 2 → Poly (Poly R n) n)
  refine ⟨s,G,?_⟩
  intro k _ φ h
  let ev := eval₂Hom φ h
  have comp : ev.comp C=φ := RingHom.ext fun t ↦ eval₂_C ..
  have left : map ev D=polar (map φ F) h := by
    simp [D,polar,map_map,comp,pderiv_map,smul_eq_C_mul,ev]
  have right : map ev L=map φ F := by simp only [L,map_map,comp]
  have both : (fun i ↦ map ev ((![D,L] : Fin 2 → Poly (Poly R n) n) i)) =
      (![polar (map φ F) h,map φ F] : Fin 2 → Poly k n) := by
    funext i
    fin_cases i <;> first | exact left | exact right
  exact (eqs k ev).trans (congrArg singularCI both)

/-- A base dimension bound for any specified set of singular polar
fibre dimensions survives every specialization passing the fixed tests. -/
theorem polarFibreJump_reductionTests (F : Poly R n) (d : ℕ) :
    ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ t∈T, φ t=0 ↔ ψ t=0) →
      ∀ P : WithBot ℕ∞ → Prop, dimAtMost {h | P (affineDim (polarInfinity (map φ F) h))} d →
        dimAtMost {h | P (affineDim (polarInfinity (map ψ F) h))} d := by
  obtain ⟨s,G,realize⟩ := polarInfinity_equations F
  obtain ⟨T,keep⟩ := fibreJump_reductionTests 1 G d
  refine ⟨T,?_⟩
  intro k l _ _ _ _ φ ψ same P
  simpa only [realize] using keep k l φ ψ same P

end DimensionGrowth
