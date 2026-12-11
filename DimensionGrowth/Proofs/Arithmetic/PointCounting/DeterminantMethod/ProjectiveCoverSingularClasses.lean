/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverFiniteProjection
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverChartHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarChartFibres
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Integral finite projections for occupied projective residue classes. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical BigOperators
namespace DimensionGrowth

variable {R k : Type} [CommRing R] [Field k]

/-- A single direction from the degree grid works for all occupied
classes at this prime. Its first coordinate is exactly one. -/
theorem projectiveResidue_gridCentre {n δ : ℕ} (red : R →+* k) (F : Poly R (n+1))
    (hom : F.IsHomogeneous δ) (nonzero : MvPolynomial.map red F ≠ 0) (large : δ < ringChar k) :
    ∃ u : Fin n → Fin (δ+1), red (eval (Fin.cons (1:R) (fun i ↦ ((u i).val:R))) F) ≠ 0 := by
  let H := MvPolynomial.map red F
  let g := integralFirstChart H
  obtain ⟨d,hd⟩ := support_nonempty.mpr nonzero
  have hH := hom.map red
  have ng : g ≠ 0 := by
    intro z
    have eq := integralFirstChart_coeff H hH d hd
    change g.coeff d.tail = H.coeff d at eq
    exact mem_support_iff.mp hd (eq.symm.trans (by simp [z]))
  have dg : g.totalDegree ≤ δ := by
    have bound := totalDegree_aeval_le (D := 1) H (f := Fin.cons (1 : Poly k n) X)
      (fun i _ ↦ by cases i using Fin.cases <;> simp)
    exact bound.trans ((mul_one _).le.trans hH.totalDegree_le)
  obtain ⟨u,hit⟩ := positiveChar_boundedPolynomialValue g ng dg large
  refine ⟨u,?_⟩
  rw [map_eval]
  have coords : red ∘ Fin.cons (1:R) (fun i ↦ ((u i).val:R)) = Fin.cons (1:k) (fun i ↦ ((u i).val:k)) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [coords]
  change eval (Fin.cons 1 (fun i ↦ ((u i).val:k))) H ≠ 0
  rw [←firstChart_eval]
  simpa only [g,integralFirstChart,firstChart,map_one] using hit

private def fibreBinary {n N : ℕ} (v : Vec R N) (B : Vec (Poly R n) N) (F : Poly R N) : Poly (Poly R n) 2 :=
  aeval (R := Poly R n) (fun i ↦ C (C (v i)) * X 0 + C (B i) * X 1) (MvPolynomial.map (C (σ := Fin n)) F)

private def fibrePolynomial {n N : ℕ} (v : Vec R N) (B : Vec (Poly R n) N) (F : Poly R N) : Polynomial (Poly R n) :=
  aeval ![Polynomial.X,1] (fibreBinary v B F)

private theorem fibrePolynomial_eval {n N : ℕ} (v : Vec R N) (B : Vec (Poly R n) N)
    (F : Poly R N) (z : Vec R n) (w : R) :
    (fibrePolynomial v B F).eval₂ (eval z) w = eval (fun i ↦ w*v i+eval z (B i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [fibrePolynomial,fibreBinary]
  | add f g hf hg => simpa only [fibrePolynomial,fibreBinary,map_add,Polynomial.eval₂_add] using congrArg₂ (·+·) hf hg
  | mul_X f i hf =>
    simp only [fibrePolynomial,fibreBinary,map_mul,map_X,aeval_X,map_add,aeval_C,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_one,
      Polynomial.eval₂_mul,Polynomial.eval₂_add,Polynomial.eval₂_X,
      Polynomial.algebraMap_eq,Polynomial.eval₂_C,eval_C,eval_X] at hf ⊢
    rw [hf,mul_comm (v i)]

private theorem fibrePolynomial_degree {n N δ : ℕ} (v : Vec R N) (B : Vec (Poly R n) N)
    (F : Poly R N) (hom : F.IsHomogeneous δ) (nonzero : eval v F ≠ 0) :
    (fibrePolynomial v B F).natDegree = δ ∧ (fibrePolynomial v B F).leadingCoeff = C (eval v F) := by
  let Q := fibreBinary v B F
  have linear (i : Fin N) : (C (C (v i)) * X (0:Fin 2) + C (B i) * X 1).IsHomogeneous 1 :=
    ((isHomogeneous_X _ _).C_mul _).add ((isHomogeneous_X _ _).C_mul _)
  have hQ : Q.IsHomogeneous δ := by
    simpa only [Q,fibreBinary,one_mul,mul_one] using (hom.map (MvPolynomial.C (σ := Fin n))).aeval _ linear
  obtain ⟨g,upper,eq,_⟩ := binaryForm_univariate Q hQ
  have affine : fibrePolynomial v B F = g := by
    change aeval ![Polynomial.X,1] Q = g
    rw [←eq,Polynomial.aeval_homogenize_X_one g upper]
  have inf (P : Poly R N) : (aeval (R := Poly R n) (![1,0] : Vec (Poly R n) 2)) (fibreBinary v B P) = C (eval v P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [fibreBinary]
    | add f g hf hg => simpa only [fibreBinary,map_add] using congrArg₂ (·+·) hf hg
    | mul_X f i hf => simpa [fibreBinary,hf] using congrArg (· * C (v i)) hf
  have val := inf F
  change aeval ![1,0] Q = _ at val
  rw [←eq,Polynomial.aeval_homogenize_one_zero,Algebra.algebraMap_self_apply] at val
  have deg := upper.antisymm (Polynomial.le_natDegree_of_ne_zero (val ▸ (MvPolynomial.C_ne_zero.mpr nonzero)))
  rw [affine,Polynomial.leadingCoeff,deg,val]
  exact ⟨rfl,rfl⟩

/-- Each occupied residue class of a nonzero homogeneous reduction admits
an integral projection of degree δ. At every precision it therefore costs
at most δ copies of the Taylor basis in n parameters. -/
theorem projectiveClass_finiteJets [Nontrivial R] {n m δ : ℕ} (red : R →+* k) (surj : Function.Surjective red)
    (F : Poly R (n+2)) (hom : F.IsHomogeneous δ) (positive : 0 < δ)
    (nonzero : MvPolynomial.map red F ≠ 0) (large : δ < ringChar k)
    (x : Fin m → Vec R (n+2)) (on : ∀ i, eval (x i) F = 0) (b : Vec k (n+2)) (nb : b ≠ 0)
    (repr : ∀ i, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b) (o : Fin m) (t q : ℕ) :
    ∃ V : Fin δ → (Fin n →₀ ℕ) → Fin m → R, ∀ G : Poly R (n+2), G.IsHomogeneous t →
      ∃ c : Fin δ → (Fin n →₀ ℕ) → R, ∀ i, eval (x i) G -
        ∑ j : Fin δ, ∑ d ∈ jetExponents n q, c j d*V j d i ∈ (RingHom.ker red)^q := by
  obtain ⟨u,unit⟩ := projectiveResidue_gridCentre red F hom nonzero large
  let v : Vec R (n+2) := Fin.cons (1:R) (fun i ↦ ((u i).val:R))
  let vr := red ∘ v
  let H := MvPolynomial.map red F
  have hH := hom.map red
  have ev : red (eval v F) ≠ 0 := unit
  have hit : eval vr H ≠ 0 := by simpa only [map_eval,vr,H] using ev
  have nz : eval v F ≠ 0 := fun eq ↦ ev (by rw [eq,map_zero])
  choose s ns rep using repr
  have bon : eval b H = 0 := by
    have eq := congrArg red (on o)
    rw [map_eval,rep o,hH.eval_smul,map_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (ns o))
  let base (i : Fin m) (l : Fin (n+1)) := x i l.succ - x i 0*v l.succ
  let residue (l : Fin (n+1)) := b l.succ - b 0*vr l.succ
  have projnz : residue ≠ 0 := by
    intro zero
    have aligned : b = b 0 • vr := by
      funext l
      cases l using Fin.cases with
      | zero => simp [vr,v]
      | succ l => exact sub_eq_zero.mp (congrFun zero l)
    have non : b 0 ≠ 0 := fun z ↦ nb (by simpa [z] using aligned)
    rw [aligned,hH.eval_smul] at bon
    exact mul_ne_zero (pow_ne_zero _ non) hit bon
  obtain ⟨j,bj⟩ : ∃ j, residue j ≠ 0 := by by_contra! zero; exact projnz (funext zero)
  have baseRep (i) : ∃ a : k, a ≠ 0 ∧ red ∘ base i = a • residue := by
    refine ⟨s i,ns i,?_⟩
    funext l
    change red (x i l.succ - x i 0*v l.succ) = s i*(b l.succ-b 0*vr l.succ)
    rw [map_sub,map_mul,show red (x i l.succ) = s i*b l.succ from congrFun (rep i) l.succ,
      show red (x i 0) = s i*b 0 from congrFun (rep i) 0]
    dsimp only [vr,Function.comp_apply]
    ring
  obtain ⟨a,h,r,z,_,_,ur,restore,_,same⟩ := projectiveClass_commonChart red base residue j bj baseRep
  let B : Vec (Poly R n) (n+2) := Fin.cons 0 (j.insertNth (C a) X)
  let y (i : Fin m) := r i * x i 0
  have recover (i) : (fun l ↦ y i*v l+eval (z i) (B l)) = r i • x i := by
    funext l
    cases l using Fin.cases with
    | zero => simp [B,y,v,Pi.smul_apply]
    | succ l =>
      have evalBase : eval (z i) ((j.insertNth (C a) X : Vec (Poly R n) (n+1)) l) = (j.insertNth a (z i) : Vec R (n+1)) l := by
        induction l using j.succAboveCases <;> simp
      have h := congrFun (restore i) l
      change (j.insertNth a (z i) : Vec R (n+1)) l = r i*(x i l.succ-x i 0*v l.succ) at h
      change r i*x i 0*v l.succ+eval (z i) ((j.insertNth (C a) X : Vec (Poly R n) (n+1)) l) = r i*x i l.succ
      rw [evalBase,h]
      ring
  let g := fibrePolynomial v B F
  have root (i) : g.eval₂ (eval (z i)) (y i) = 0 := by
    rw [show g = _ from rfl,fibrePolynomial_eval,recover,hom.eval_smul,on,mul_zero]
  obtain ⟨degree,leading⟩ := fibrePolynomial_degree v B F hom nz
  obtain ⟨M,gen⟩ := unitLeadingFibre_residueJets red surj z _ same y g (eval v F) leading ev degree positive root o q
  choose w inv using fun i ↦ projectiveResidue_inverseModPow red surj (r i^t)
    (by rw [map_pow]; exact pow_ne_zero _ (ur i)) q
  refine ⟨fun j d i ↦ w i*M j d i,fun G hG ↦ ?_⟩
  obtain ⟨c,approx⟩ := gen (fibrePolynomial v B G)
  refine ⟨c,fun i ↦ ?_⟩
  have rel := approx i
  rw [fibrePolynomial_eval,recover,hG.eval_smul] at rel
  have mem := ((RingHom.ker red)^q).add_mem
    (((RingHom.ker red)^q).mul_mem_left (w i) rel)
    (((RingHom.ker red)^q).mul_mem_right (eval (x i) G) (inv i))
  have sum : (∑ j : Fin δ, ∑ d ∈ jetExponents n q, c j d*(w i*M j d i)) =
      w i*∑ j : Fin δ, ∑ d ∈ jetExponents n q, c j d*M j d i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [sum]
  convert mem using 1
  ring

end DimensionGrowth
