/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ContainedSpacePluckerIncidence
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGroundSpace
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
import Mathlib.NumberTheory.Height.Basic
import TauCeti.NumberTheory.Height.Affine

/-! Polynomial height of a geometrically unique linear space inside a cubic, applied to the
codimension-two tangent space in the regular quotient count in eight effective variables. All
constants are fixed before the coefficients of the equation. -/

public noncomputable section
open Module Matrix MvPolynomial Height
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {r s n : ℕ}

/-- On a fixed chart every individual minor is a finite coordinate of
the same integer incidence. The arithmetic ground field is unchanged. -/
private theorem chartMinor_bound (e : Fin r ⊕ Fin s ≃ Fin n) (c : Fin r → Fin n) :
    ∃ C A : ℝ, 0<C ∧ 0<A ∧ ∀ (t : Vec K (FlagParameters n)) (w : Vec K (r*s)),
      let ι := algebraMap K (Alg K)
      let G := flagCubicModel (n:=n) (extendVec ι t)
      let v := extendVec ι w
      G.IsHomogeneous 3 → (∀ y∈(chartSectionMap e v).range, eval y G=0) →
      (∀ z : Vec (Alg K) (r*s), (∀ y∈(chartSectionMap e z).range, eval y G=0) → z=v) →
      mulHeight₁ (rowMinor (containedSpaceFrame e w) c)≤C*mulHeight (Fin.snoc t 1)^A := by
  classical
  obtain ⟨C,A,pos,exp,bound⟩ := finiteCoordinateHeight_bound K (FlagParameters n) (r*s+1)
    (containedSpaceMinorEquations e c) []
  refine ⟨C,A,pos,exp,?_⟩
  intro t w ι G v hom van unique
  let j := Fin.last (r*s)
  let a := rowMinor (containedSpaceFrame e w) c
  let I := incidenceFibre (containedSpaceMinorEquations e c) [] (extendVec ι t)
  have minor : rowMinor (containedSpaceFrame e v) c=ι a := by
    rw [show containedSpaceFrame e v=(containedSpaceFrame e w).map ι from (containedSpaceFrame_map ..).symm,rowMinor_map]
  have test := containedSpaceMinor_incidence e c (extendVec ι t)
  have point : Fin.snoc v (ι a)∈I := by
    apply (test _ hom).mpr
    simpa only [Fin.snoc_last,Fin.init_snoc] using And.intro minor.symm van
  have single : ∀ z∈I, z j=ι a := by
    intro z hz
    obtain ⟨f,on⟩ := (test z hom).mp hz
    exact f.trans ((congrArg (fun x ↦ rowMinor (containedSpaceFrame e x) c) (unique _ on)).trans minor)
  have finite : ((fun z : Vec (Alg K) (r*s+1) ↦ z j) '' I).Finite :=
    (Set.finite_singleton (ι a)).subset (Set.image_subset_iff.mpr single)
  let idₐ := IsScalarTower.toAlgHom K K (Alg K)
  have h := bound t j finite K idₐ a ⟨_,point,Fin.snoc_last ..⟩
  simpa only [finrank_self,Nat.cast_one,div_one,Real.rpow_one] using h

/-- A ground-field vector space which is the unique geometric
contained r-space of a nonzero cubic has bounded relative Plücker
height, uniformly in the equation and in the pivot chart. -/
theorem uniqueCubicSpace_height (K : Type) [Field K] [NumberField K] (r s n : ℕ) (ambient : r+s=n) :
    ∃ C A : ℝ, 0<C ∧ 0<A ∧ ∀ (F : Poly K n) (S : Submodule K (Vec K n)),
      F.IsHomogeneous 3 → F≠0 → finrank K S=r → (∀ x∈baseSpace S, eval x (geometric F)=0) →
      (∀ U : Submodule (Alg K) (Vec (Alg K) n), finrank (Alg K) U=r →
        (∀ x∈U, eval x (geometric F)=0) → U=baseSpace S) → planeHeight S≤C*coeffHeight F^A := by
  classical
  let I := (Fin r ⊕ Fin s ≃ Fin n) × (Fin r → Fin n)
  choose D a pos exp bounds using fun i : I ↦ chartMinor_bound (K:=K) i.1 i.2
  have upper (g : I → ℝ) (hg : ∀ i, 0<g i) : 0<(∑ i,g i)+1 ∧ ∀ i,g i≤(∑ i,g i)+1 := by
    have nn := Finset.sum_nonneg (s:=Finset.univ) fun i _ ↦ (hg i).le
    refine ⟨by linarith,fun i ↦ ?_⟩
    have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ ↦ (hg j).le) (Finset.mem_univ i)
    linarith
  let M := (∑ i,D i)+1
  let A := (∑ i,a i)+1
  let q := Fintype.card (Fin r → Fin n)
  have hm : 0<M := (upper D pos).1
  have ha : 0<A := (upper a exp).1
  refine ⟨M^q,A*(q+1),pow_pos hm _,mul_pos ha (by positivity),?_⟩
  intro F S hom nz rank van unique
  obtain ⟨e,w,space,geom⟩ := subspace_frameChart ambient S rank
  obtain ⟨u,t,normalized,ht⟩ := flagCubicModel_normalized F hom nz
  let ι := algebraMap K (Alg K)
  let v := extendVec ι w
  let G := flagCubicModel (n:=n) (extendVec ι t)
  let b := Units.map ι.toMonoidHom u
  have eq : G=(b:Alg K) • geometric F := by
    rw [show G=map ι (flagCubicModel t) from (flagCubicModel_map ι t).symm,normalized]
    simp only [smul_eq_C_mul,map_mul,MvPolynomial.map_C]
    rfl
  have gc : G.IsHomogeneous 3 := by rw [eq,smul_eq_C_mul]; exact (hom.map ι).C_mul _
  have zeros (x) : eval x G=0 ↔ eval x (geometric F)=0 := by
    rw [eq,smul_eq_C_mul,map_mul,eval_C,mul_eq_zero,or_iff_right b.ne_zero]
  have inChart : (chartSectionMap e v).range=baseSpace S :=
    SetLike.coe_injective ((chartSectionMap_range e v).trans geom.symm)
  have original (y) (hy : y∈(chartSectionMap e v).range) : eval y G=0 :=
    (zeros y).mpr (van y (inChart ▸ hy))
  have fixed (z : Vec (Alg K) (r*s)) (on : ∀ y∈(chartSectionMap e z).range, eval y G=0) : z=v := by
    have dim := (LinearMap.finrank_range_of_inj (chartSectionMap_injective e z)).trans (finrank_fin_fun _)
    have same := unique _ dim (fun y hy ↦ (zeros y).mp (on y hy))
    apply chartSection_injective e
    rw [←chartSectionMap_range,←chartSectionMap_range,same,inChart]
  have hp : 0≤coeffHeight F := (mulHeight_pos _).le
  have one : 1≤coeffHeight F := one_le_mulHeight _
  have each (c : Fin r → Fin n) : mulHeight₁ (rowMinor (containedSpaceFrame e w) c)≤M*coeffHeight F^A := by
    let i : I := (e,c)
    apply (bounds i t w gc original fixed).trans
    exact mul_le_mul ((upper D pos).2 i) ((Real.rpow_le_rpow (mulHeight_pos _).le ht (exp i).le).trans
      (Real.rpow_le_rpow_of_exponent_le one ((upper a exp).2 i))) (Real.rpow_nonneg (mulHeight_pos _).le _) hm.le
  rw [space,containedSpaceFrame_height]
  calc
    _ ≤ ∏ c,mulHeight₁ (rowMinor (containedSpaceFrame e w) c) :=
      (mulHeight_le_mulHeightAff _).trans (mulHeightAff_le_prod_mulHeight₁ _)
    _ ≤ ∏ _ : Fin r → Fin n,M*coeffHeight F^A :=
      Finset.prod_le_prod₀ (fun _ _ ↦ (mulHeight₁_pos _).le) (fun c _ ↦ each c)
    _ = M^q*coeffHeight F^(A*q) := by
      rw [Finset.prod_const,Finset.card_univ,mul_pow,Real.rpow_mul_natCast hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by nlinarith)) (pow_nonneg hm.le _)

/-- Tangential space height in the regular quotient count in eight effective variables, measured
before taking the vertex quotient. -/
theorem sixActive_groundSpaceHeight (K : Type) [Field K] [NumberField K] (n : ℕ) (large : 2≤n) :
    ∃ C A : ℝ, 0<C ∧ 0<A ∧ ∀ (F : Poly K n), geoForm 3 F → pencilCase F 6 sixActiveRadical →
      ∃ S : Submodule K (Vec K n), finrank K S+2=n ∧ planeHeight S≤C*coeffHeight F^A ∧
        (∀ x∈baseSpace S, eval x (geometric F)=0) ∧
        ∀ U : Submodule (Alg K) (Vec (Alg K) n), n≤finrank (Alg K) U+2 →
          (∀ x∈U, eval x (geometric F)=0) → U=baseSpace S := by
  obtain ⟨C,A,pos,exp,bound⟩ := uniqueCubicSpace_height K (n-2) 2 n (by omega)
  refine ⟨C,A,pos,exp,?_⟩
  intro F geo model
  obtain ⟨S,rank,van,unique⟩ := sixActive_groundSpace F model
  refine ⟨S,rank,bound F S geo.1 (fun z ↦ geo.2.ne_zero (by simp [geometric,z])) (by omega)
    van (fun U dim ↦ unique U (by omega)),van,unique⟩

end DimensionGrowth
