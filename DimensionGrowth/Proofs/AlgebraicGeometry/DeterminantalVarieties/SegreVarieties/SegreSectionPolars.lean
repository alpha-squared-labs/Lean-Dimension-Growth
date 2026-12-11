/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreLeadingCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollDivisors
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussRelations
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext

/-! On the two rulings of the rank-one Segre hyperplane the two residual
quadrics have complementary tangencies. We apply the product rule in
the parameter ring before evaluating at any point of either ruling. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
private theorem segreRowsModel (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) {W : Set (Vec k 6)}
    (model : ∀ x,x∈W ↔ ∃ (u : Vec k 2) (v : Vec k 3),M x=vecMulVec u v) :
    ∀ x,x∈W ↔ ∃ (s t : k) (v : Vec k 3),M x 0=s • v ∧ M x 1=t • v := by
  intro x
  rw [model]
  constructor
  · rintro ⟨u,v,eq⟩
    exact ⟨u 0,u 1,v,by rw [eq];rfl,by rw [eq];rfl⟩
  · rintro ⟨s,t,v,h0,h1⟩
    exact ⟨![s,t],v,funext fun i ↦ by fin_cases i; exact h0; exact h1⟩

/-- Any direction in the leading hyperplane annihilates the polar of
one residual quadric on the lower-row ruling, and that of the other
on the rank-one locus with zero first column. -/
theorem segreThreefold_sectionPolars (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) {W : Set (Vec k 6)}
    (model : ∀ x,x∈W ↔ ∃ (u : Vec k 2) (v : Vec k 3),M x=vecMulVec u v)
    {L A B C₀ : Poly k 6} (lin : L.IsHomogeneous 1) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2)
    (leading : ∀ x,eval x L=M x 0 0) (proper : L∉vanishingIdeal k W)
    (data : let J := vanishingIdeal k W⊔Ideal.span {L}; A∉J ∧ B∉J ∧ B*A∈J) (sing : W⊆singularCone (L*C₀-B*A)) :
    let row (Q : Poly k 6) := ∀ w : Vec k 6, M w 0 0=0 → ∀ b : Vec k 3,
      eval (M.symm (of ![(0 : Vec k 3),b])) (polar Q w)=0
    let col (Q : Poly k 6) := ∀ w : Vec k 6, M w 0 0=0 → ∀ (u : Vec k 2) (v : Vec k 3),v 0=0 →
      eval (M.symm (vecMulVec u v)) (polar Q w)=0
    (row A ∧ col B) ∨ (row B ∧ col A) := by
  intro row col
  let φ := aeval (R:=k) (segreThreefold_forms M)
  let i : Fin 5 := (0:Fin 2).castAdd 3
  let j : Fin 5 := (0:Fin 3).natAdd 2
  have rows := segreRowsModel M model
  have split : φ L=X i*X j := by
    apply MvPolynomial.funext
    intro z
    let u (t : Fin 2) := z (t.castAdd 3)
    let v (t : Fin 3) := z (t.natAdd 2)
    have sep : Fin.append u v=z := Fin.append_castAdd_natAdd
    rw [←sep,segreThreefold_eval,leading,M.apply_symm_apply]
    simp only [vecMulVec_apply,map_mul,eval_X,i,j,Fin.append_left,Fin.append_right]
  obtain ⟨na,nb,prod⟩ := segreThreefold_residualDivisibility M rows lin qa qb proper data
  change ¬φ L∣φ A at na
  change ¬φ L∣φ B at nb
  change φ L∣φ B*φ A at prod
  rw [split] at na nb prod
  have rel : IsRelPrime (X i : Poly k 5) (X j) := conicScroll_masks (by decide : i≠j)
  have casesI := (prime_X (R:=k) (i:=i)).dvd_or_dvd (((dvd_mul_right ..) : X i∣X i*X j).trans prod)
  have casesJ := (prime_X (R:=k) (i:=j)).dvd_or_dvd (((dvd_mul_left ..) : X j∣X i*X j).trans prod)
  have deriv (w : Vec k 6) (hw : M w 0 0=0) :
      φ L*φ (polar C₀ w)=φ (polar B w)*φ A+φ B*φ (polar A w) := by
    let d := directionDeriv w
    have zero : φ (d (L*C₀-B*A))=0 := (segreThreefold_paramKernel _ rows _).mpr fun x hx ↦ by
      change eval x (d (L*C₀-B*A))=0
      rw [directionDeriv_apply,eval_polar_eq_dot_gradient,show gradientAt (L*C₀-B*A) x=0 from funext (sing hx).2]
      exact dotProduct_zero _
    have dL : d L=0 := by rw [directionDeriv_apply,polar_homogeneous_one lin,leading,hw,map_zero]
    rw [map_sub,Derivation.leibniz,Derivation.leibniz,dL,smul_zero,add_zero] at zero
    simp only [smul_eq_mul,map_sub,map_add,map_mul,d,directionDeriv_apply] at zero
    linear_combination zero
  have cancel {Q S : Poly k 6} (idx : Fin 5) (pL : X idx∣φ L) (pQ : X idx∣φ Q) (pS : ¬X idx∣φ S)
      (sum : ∀ w,M w 0 0=0 → φ L*φ (polar C₀ w)=φ (polar S w)*φ Q+φ S*φ (polar Q w))
      (w : Vec k 6) (hw : M w 0 0=0) : X idx∣φ (polar Q w) := by
    have kill : X idx∣φ S*φ (polar Q w) := by
      have h := dvd_sub (dvd_mul_of_dvd_left pL (φ (polar C₀ w))) (dvd_mul_of_dvd_right pQ (φ (polar S w)))
      rwa [sum w hw,add_sub_cancel_left] at h
    exact ((prime_X (R:=k) (i:=idx)).dvd_or_dvd kill).resolve_left pS
  have pair (Q S : Poly k 6) (iq : X i∣φ Q) (js : X j∣φ S) (is : ¬X i∣φ S) (jq : ¬X j∣φ Q)
      (sum : ∀ w,M w 0 0=0 → φ L*φ (polar C₀ w)=φ (polar S w)*φ Q+φ S*φ (polar Q w)) : row Q ∧ col S := by
    have di := cancel i (split ▸ dvd_mul_right ..) iq is sum
    have dj := cancel j (split ▸ dvd_mul_left ..) js jq fun w hw ↦ (sum w hw).trans (by ring)
    constructor
    · intro w hw b
      obtain ⟨h,e⟩ := di w hw
      have value := congrArg (eval (Fin.append (![0,1]:Vec k 2) b)) e
      rw [segreThreefold_eval,map_mul,eval_X,Fin.append_left] at value
      have matrix : vecMulVec (![0,1]:Vec k 2) b=of ![(0 : Vec k 3),b] := by
        ext a t; fin_cases a <;> simp [vecMulVec]
      rw [←matrix]
      simpa using value
    · intro w hw u v hv
      obtain ⟨h,e⟩ := dj w hw
      have value := congrArg (eval (Fin.append u v)) e
      rw [segreThreefold_eval,map_mul,eval_X,Fin.append_right,hv,zero_mul] at value
      exact value
  rcases casesI with ib | ia <;> rcases casesJ with jb | ja
  · exact (nb (rel.mul_dvd ib jb)).elim
  · exact Or.inr (pair B A ib ja (fun ia ↦ na (rel.mul_dvd ia ja)) (fun jb ↦ nb (rel.mul_dvd ib jb))
      fun w hw ↦ (deriv w hw).trans (by ring))
  · exact Or.inl (pair A B ia jb (fun ib ↦ nb (rel.mul_dvd ib jb)) (fun ja ↦ na (rel.mul_dvd ia ja)) deriv)
  · exact (na (rel.mul_dvd ia ja)).elim

end DimensionGrowth
