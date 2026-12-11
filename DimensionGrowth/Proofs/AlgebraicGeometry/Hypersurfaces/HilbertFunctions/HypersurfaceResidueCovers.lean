/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.HypersurfaceMultiplicityBudget
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.HighMultiplicityPlanePoints
import Mathlib.Tactic

/-! The low-multiplicity portion of an original projective hypersurface
is covered by at most q^(n+2) proper-degree equations at a prime of norm q.
No reduction of the hypersurface is assumed to be reduced or integral. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical
namespace DimensionGrowth

theorem hypersurface_lowMultiplicityPrimeCoverAtScale {K : Type} [Field K] [NumberField K]
    {n δ m : ℕ} {A B L : ℝ} {F : Poly K (n+2)} (model : HypersurfaceIntegralFrame F δ A)
    (hom : F.IsHomogeneous δ) (dim : 0<n) (degree : 4*(n+1)≤δ) (aOne : 1≤A) (bTwo : 2≤B)
    (P : Ideal (𝓞 K)) (np : P≠⊥) (maximal : P.IsMaximal) (content : A<P.absNorm)
    (lOne : 1≤L)
    (large : 4*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B)<L*Real.log P.absNorm)
    (cutoff : ∀ μ : ℕ, μ<m → ((n:ℝ)+1)*μ*L^n≤δ) :
    ∃ T : Finset (Poly K (n+2)), T.card≤P.absNorm^(n+2) ∧
      (∀ G∈T, G≠0 ∧ G.IsHomogeneous (δ-1)) ∧ ∀ p∈atHeight (hypersurface F) B,
        ¬residueOrderAtLeast P maximal model.equation (model.x p) m → ∃ G∈T, p∈hypersurface G := by
  letI := maximal
  let k := 𝓞 K ⧸ P
  letI : Field k := Ideal.Quotient.field P
  letI : Finite k := Ring.HasFiniteQuotients.finiteQuotient np
  letI : Fintype k := Fintype.ofFinite k
  let red := Ideal.Quotient.mk P
  have ker : RingHom.ker red=P := Ideal.mk_ker
  let X := atHeight (hypersurface F) B
  let fin := atHeight_finite (hypersurface F) B
  let T (b : Vec k (n+2)) := fin.toFinset.filter (fun p ↦ red ∘ model.x p=b ∧
    ¬residueOrderAtLeast P maximal model.equation (model.x p) m)
  have width (p) (hp : p∈X) (j) : integralWidth (model.x p j:K) (A*B) :=
    ⟨(model.width p j).1,fun v ↦ ((model.width p j).2 v).trans
      (mul_le_mul_of_nonneg_left hp.2 (zero_le_one.trans aOne))⟩
  have cut (b : Vec k (n+2)) : ∃ G : Poly K (n+2), G≠0 ∧ G.IsHomogeneous (δ-1) ∧
      ∀ p∈T b, p∈hypersurface G := by
    by_cases present : (T b).Nonempty
    swap
    · exact ⟨MvPolynomial.X 0^(δ-1),pow_ne_zero _ (X_ne_zero _),
        by simpa only [mul_one,one_mul] using (isHomogeneous_X K (0:Fin (n+2))).pow (δ-1),
        fun p hp ↦ (present ⟨p,hp⟩).elim⟩
    obtain ⟨q,hq⟩ := present
    obtain ⟨mem,eq,low⟩ := Finset.mem_filter.mp hq
    have hqX := fin.mem_toFinset.mp mem
    have nb : b≠0 := eq ▸ model.pointReduction P content q
    let f := MvPolynomial.map red model.equation
    have van : eval b f=0 := eq ▸ (MvPolynomial.map_eval red (model.x q) model.equation).symm.trans
      ((congrArg red (model.point_on hom q hqX.1)).trans red.map_zero)
    have outside : ¬pointOrderAtLeast f b m := by
      change ¬pointOrderAtLeast f (red ∘ model.x q) m at low
      rwa [eq] at low
    obtain ⟨μ,pos,smaller,order,exactOrder⟩ := exists_exactPointOrder_below f b van outside
    have hT (p : T b) : p.val∈X := fin.mem_toFinset.mp (Finset.mem_filter.mp p.property).1
    obtain ⟨G,nG,hG,all⟩ := hypersurface_lowMultiplicityClassEquationAtScale dim degree pos aOne bTwo red
      Ideal.Quotient.mk_surjective (by rwa [ker]) lOne (by rwa [ker]) (cutoff μ smaller)
      model.equation model.homogeneous (fun p : T b ↦ model.x p.val)
      (fun p ↦ model.point_on hom p.val (hT p).1) (fun p ↦ width _ (hT p)) b nb
      (fun p ↦ ⟨1,one_ne_zero,(Finset.mem_filter.mp p.property).2.1.trans (one_smul k b).symm⟩) order exactOrder
    refine ⟨G,nG,hG,?_⟩
    intro p hp
    obtain ⟨a,na,lift⟩ := model.lifts p
    have zero := all ⟨p,hp⟩
    change eval ((algebraMap (𝓞 K) K) ∘ model.x p) G=0 at zero
    rw [lift,hG.eval_smul] at zero
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ na)
  choose forms nz homogeneous cover using cut
  have count : Fintype.card k=P.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  refine ⟨Finset.univ.image forms,Finset.card_image_le.trans (by
    simp only [Finset.card_univ,Vec,Fintype.card_fun,Fintype.card_fin,count,le_refl]),?_,?_⟩
  · rintro G hG
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hG
    exact ⟨nz b,homogeneous b⟩
  · intro p hp low
    let b := red ∘ model.x p
    exact ⟨forms b,Finset.mem_image_of_mem forms (Finset.mem_univ b),
      cover b p (Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr hp,rfl,low⟩)⟩

theorem hypersurface_lowMultiplicityPrimeCover {K : Type} [Field K] [NumberField K]
    {n δ m : ℕ} {A B : ℝ} {F : Poly K (n+2)} (model : HypersurfaceIntegralFrame F δ A)
    (hom : F.IsHomogeneous δ) (dim : 0<n) (degree : 4*(n+1)≤δ) (aOne : 1≤A) (bTwo : 2≤B)
    (P : Ideal (𝓞 K)) (np : P≠⊥) (maximal : P.IsMaximal) (content : A<P.absNorm)
    (large : 4*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)<Real.log P.absNorm)
    (cutoff : ∀ μ : ℕ, μ<m → ((n:ℝ)+1)*μ*(1+Real.log B)^n≤δ) :
    ∃ T : Finset (Poly K (n+2)), T.card≤P.absNorm^(n+2) ∧
      (∀ G∈T, G≠0 ∧ G.IsHomogeneous (δ-1)) ∧ ∀ p∈atHeight (hypersurface F) B,
        ¬residueOrderAtLeast P maximal model.equation (model.x p) m → ∃ G∈T, p∈hypersurface G := by
  let c := ((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A
  have bp : 0≤Real.log B := Real.log_nonneg (by linarith)
  have cp : 0≤c := by dsimp only [c]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]
  apply hypersurface_lowMultiplicityPrimeCoverAtScale model hom dim degree aOne bTwo P np maximal content
    (le_add_of_nonneg_right bp) _ cutoff
  calc
    4*(c+Real.log B) ≤ (1+Real.log B)*(4*(c+1)) := by nlinarith only [mul_nonneg cp bp]
    _ < _ := mul_lt_mul_of_pos_left large (by linarith only [bp])

end DimensionGrowth
