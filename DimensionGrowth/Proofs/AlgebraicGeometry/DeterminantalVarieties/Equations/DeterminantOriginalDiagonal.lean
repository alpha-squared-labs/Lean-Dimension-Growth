/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantResidueSurface
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCorrelations
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The diagonal of the determinant and hyperplane-section counts at its prescribed large prime. A bounded
integral shear puts a smooth cubic surface in the reduction. The inverse
shear carries the original box into a fixed enlargement on which the
auxiliary smooth weight is identically one. -/

public noncomputable section
open NumberField Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

private def inverseGraph {R : Type} [Ring R] {m s : ℕ}
    (T : Matrix (Fin s) (Fin m) R) (x : Vec R (m+s)) : Vec R (m+s) :=
  Fin.append (front x) (back x - T *ᵥ front x)

private theorem inverseGraph_injective {R : Type} [Ring R] {m s : ℕ}
    (T : Matrix (Fin s) (Fin m) R) : Function.Injective (inverseGraph T) := by
  intro x y eq
  have pair := (Fin.appendEquiv (α:=R) m s).injective
    (a₁:=(front x,back x - T *ᵥ front x)) (a₂:=(front y,back y - T *ᵥ front y)) eq
  have hd := congrArg Prod.fst pair
  have tl := congrArg Prod.snd pair
  change front x=front y at hd
  change back x-T *ᵥ front x=back y-T *ᵥ front y at tl
  rw [hd] at tl
  exact (Fin.append_castAdd_natAdd (m:=m) (n:=s) (f:=x)).symm.trans
    ((congrArg₂ Fin.append hd (sub_left_inj.mp tl)).trans Fin.append_castAdd_natAdd)

private theorem inverseGraph_reduces {R k : Type} [CommRing R] [Field k] {m s : ℕ}
    (ρ : R →+* k) (T : Matrix (Fin s) (Fin m) R) (x : Vec R (m+s)) :
    polarGraphShear (T.map ρ).mulVecLin (ρ ∘ inverseGraph T x)=ρ ∘ x := by
  have app (v : Vec R m) (z : Vec R s) :
      ρ ∘ Fin.append v z = Fin.append (ρ ∘ v) (ρ ∘ z) := by
    funext i; cases i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]
  rw [inverseGraph,app,polarGraphShear_append]
  have tl : ρ ∘ (back x-T *ᵥ front x)+(T.map ρ).mulVecLin (ρ ∘ front x) = ρ ∘ back x := by
    funext i
    change ρ (back x i - (T *ᵥ front x) i) + (T.map ρ *ᵥ (ρ ∘ front x)) i = ρ (back x i)
    rw [map_sub,←ρ.map_mulVec T (front x) i,sub_add_cancel]
  rw [tl,←app,show Fin.append (front x) (back x)=x from Fin.append_castAdd_natAdd]

private theorem inverseGraph_box (K : Type) [Field K] [NumberField K] (m s D : ℕ) (A : ℝ) (ao : 1≤A) :
    ∃ M ≥ (1:ℝ), ∀ B ≥ (0:ℝ), ∀ (W : Matrix (Fin s) (Fin m) (Fin (D+1))) (x : Vec (𝓞 K) (m+s)),
      (∀ i, integralWidth (x i:K) (A*B)) →
      ∀ i, integralWidth ((inverseGraph (polarIntegerGraph (𝓞 K) W) x i : 𝓞 K):K) (M*B) := by
  obtain ⟨U,au,columns⟩ := boundedIntegerGraph_width K m s D A ao
  let M := 2^finrank ℚ K*U
  have up := ao.trans au
  have um : U≤M := le_mul_of_one_le_left (zero_le_one.trans up) (one_le_pow₀ (by norm_num))
  refine ⟨M,up.trans um,?_⟩
  intro B bp W x hx i
  let T := polarIntegerGraph (𝓞 K) W
  have old (j) : integralWidth (x j:K) (U*B) :=
    ⟨(hx j).1,fun v ↦ ((hx j).2 v).trans (mul_le_mul_of_nonneg_right au bp)⟩
  have row := columns B bp W (front x) (fun j ↦ hx (j.castAdd s))
  let y (j : Fin s) := ((back x j:𝓞 K):K)
  let z (j : Fin s) := ((T *ᵥ front x) j:K)
  have dif := integralDifference_mem (n:=s) (mul_nonneg (zero_le_one.trans up) bp)
    (x:=y) (y:=z) ⟨fun j ↦ (old (j.natAdd m)).1,fun j ↦ (old (j.natAdd m)).2⟩
    ⟨fun j ↦ (row j).1,fun j ↦ (row j).2⟩
  cases i using Fin.addCases with
  | left j =>
    simp only [inverseGraph,Fin.append_left]
    exact ⟨(old _).1,fun v ↦ ((old _).2 v).trans (mul_le_mul_of_nonneg_right um bp)⟩
  | right j =>
    simp only [inverseGraph,Fin.append_right,Pi.sub_apply]
    push_cast
    rw [show M*B=2^finrank ℚ K*(U*B) by exact mul_assoc ..]
    exact ⟨dif.1 j,dif.2 j⟩

/-- A uniform second-moment bound throughout the original enlarged box.
Its finite subset, cubic, residue field and integral graph may all vary.
Only the smooth-leading-form estimate is used as an analytic premise. -/
theorem detHigh_boxDiagonal (weil : Claim.smoothLeadingFormSum)
    (K : Type) [Field K] [NumberField K] (s : ℕ) (A : ℝ) (ao : 1≤A) :
    let n := 4+(s+1)
    ∃ C ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (Q : Ideal (𝓞 K)) (big : Q∈primeDyad K (B^(5/4:ℝ))),
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)], p₀<ringChar (𝓞 K ⧸ Q) → ∀ (F : Poly (𝓞 K ⧸ Q) n),
        F.IsHomogeneous 3 → detHigh (geometric F) → ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 →
        ∀ S : Finset (Vec (𝓞 K) n), (∀ x∈S,∀ i,integralWidth (x i:K) (A*B)) →
          (∑ x∈S,(centeredReal F (Ideal.Quotient.mk Q ∘ x))^2) ≤ C*B^n/(Q.absNorm:ℝ) := by
  intro n
  let b := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨D,p,hp,select⟩ := detHigh_residueGraph s
  obtain ⟨M,mo,inside⟩ := inverseGraph_box K 4 (s+1) D A ao
  obtain ⟨u,w,U,c,_,uo,cp,hw,cut,smooth⟩ := smoothBlockDiagonal weil 4 (s+1) b
  obtain ⟨B₁,room⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_gt_atTop M)
  have mp := zero_lt_one.trans_le mo
  refine ⟨c*M^n,mul_nonneg cp (pow_nonneg mp.le _),p,max 1 B₁,?_⟩
  intro B high Q big
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ch F hom model ψ nt S box
  have one := (le_max_left 1 B₁).trans high
  have bp := zero_lt_one.trans_le one
  obtain ⟨W,nz,clean⟩ := select _ ch F hom model
  let ρ := Ideal.Quotient.mk Q
  let T := polarIntegerGraph (𝓞 K) W
  let L := (polarIntegerGraph (𝓞 K ⧸ Q) W).mulVecLin
  let G := linearPullback (polarGraphShear L) F
  let e := inverseGraph T
  have same (x) : centeredReal G (ρ ∘ e x)=centeredReal F (ρ ∘ x) := by
    have mat : T.map ρ=polarIntegerGraph (𝓞 K ⧸ Q) W := by
      ext i j; exact map_natCast ρ _
    have eq := inverseGraph_reduces ρ T x
    rw [mat] at eq
    simp only [centeredReal,G,eval_linearPullback,show polarGraphShear L (ρ ∘ e x)=_ from eq]
  let V := M*B
  have bo : 1≤V := one_le_mul_of_one_le_of_one_le mo one
  have vp := zero_lt_one.trans_le bo
  let t := V^((finrank ℚ K:ℝ)⁻¹)
  have tp : 0<t := Real.rpow_pos_of_pos vp _
  have vol : t^finrank ℚ K=V := Real.rpow_inv_natCast_pow vp.le finrank_pos.ne'
  have lo : V≤(Q.absNorm:ℝ) := calc
    _ ≤ B^(1/4:ℝ)*B := mul_le_mul_of_nonneg_right (room B ((le_max_right ..).trans high)).le bp.le
    _ = B^(5/4:ℝ) := by rw [←Real.rpow_add_one bp.ne']; norm_num
    _ ≤ _ := big.2.2.1
  have hi : (Q.absNorm:ℝ)≤2*V^(1+(1:ℝ)/4) := by
    apply big.2.2.2.trans
    rw [show 1+(1:ℝ)/4=5/4 by norm_num]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow bp.le (le_mul_of_one_le_left bp.le mo) (by norm_num)) (by norm_num)
  obtain ⟨J,grid,_⟩ := cutoffGrid (K:=K) n bo uo
  have finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite := by
    apply J.finite_toSet.subset
    exact fun x hx ↦ (grid x).mpr (vol ▸ (cut n t tp x).2 hx)
  obtain ⟨g,val,_⟩ := finiteCutoffCorrelation b u w (fun z ↦ (hw z).1) Q (centeredReal G) t tp finite
  have estimate := smooth Q big.1 V t (1/4) tp bo vol lo hi (by norm_num) G ψ nt
    (coprimeThree_of_largeResidue (hp.trans_lt ch)) (homogeneous_linearPullback _ hom) nz clean g val
  have kept (x) (hx : x∈S) : g (e x)=centeredReal F (ρ ∘ x) := by
    have on := (cut n t tp (e x)).1 (vol ▸ inside B bp.le W x (box x hx))
    change cutoffProduct b u t (e x)=1 at on
    have v : g (e x)=cutoffProduct b u t (e x)*centeredReal G (ρ ∘ e x) := val (e x)
    rwa [on,one_mul,same] at v
  have compare : (∑ x∈S,(centeredReal F (ρ ∘ x))^2)≤∑ y∈g.support,(g y)^2 := calc
    _ = ∑ x∈S,(g (e x))^2 := Finset.sum_congr rfl (fun x hx ↦ by rw [kept x hx])
    _ = ∑ y∈S.image e,(g y)^2 := by
      symm
      apply Finset.sum_image
      exact (inverseGraph_injective T).injOn
    _ ≤ ∑ y∈g.support ∪ S.image e,(g y)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _ ↦ sq_nonneg _)
    _ = _ := (Finset.sum_subset Finset.subset_union_left (fun y _ hy ↦ by
      simp [Finsupp.notMem_support_iff.mp hy])).symm
  exact compare.trans (estimate.trans_eq (by change c*(M*B)^n/_=c*M^n*B^n/_; rw [mul_pow,mul_assoc]))

end DimensionGrowth
