/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryPolarClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLinePencilTrace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRadicalWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! A singular space with polar ranks at most two. At a maximal member the
kernel is isotropic for the entire family. Either a marked gradient yields an
invariant section, or all polars descend to the same binary quotient. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- A rank-two member of a bounded-rank system determines a binary quotient
unless the entire direction space preserves a hyperplane section. -/
theorem lowPolarSpace_kernelAlternative {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (S : Submodule k (Vec k n))
    (sing : (S:Set _)⊆singularCone F) (low : ∀ v∈S,(hessian F v).rank≤2)
    (u : Vec k n) (hu : u∈S) (high : 2≤(hessian F u).rank) :
    (∃ H,invariantSection F H S) ∨ S≤pencilTangentRadical F (hessian F u).mulVecLin.ker := by
  by_cases inv : ∃ H,invariantSection F H S
  · exact Or.inl inv
  right
  intro h hh
  apply (mem_pencilTangentRadical ..).mpr
  constructor
  · change hessian F u *ᵥ h=0
    have grad (w : Vec k n) (mem : w∈S) : gradientAt F w=0 := funext (sing mem).2
    simpa only [grad (u+h) (S.add_mem hu hh), grad u hu, grad h hh,zero_add,add_zero] using (cubicGradient_add hom u h).symm
  intro x hx
  by_contra marked
  apply inv
  apply singularLowPolar_markedSection hom S sing x _ ⟨h,hh,marked⟩ low
  intro v hv
  have bound (t:k) : (hessian F u+t • hessian F v).rank≤(hessian F u).rank := by
    have eq : hessian F (u+t • v)=hessian F u+t • hessian F v := by
      simp only [←cubicHessianMap_apply hom,map_add,map_smul]
    exact eq ▸ (low _ (S.add_mem hu (S.smul_mem t hv))).trans high
  have diag := (quadricHessian_spec (cubicPolar_homogeneous hom v)).2.2 x
  rw [show quadricHessian k n (polar F v)=hessian F v from cubicHessianMap_apply hom v] at diag
  have zero := symmetricPencil_kernelPair _ _ (hessian_isSymm F u) bound hx hx
  exact (mul_eq_zero.mp (diag.symm.trans zero)).resolve_left (two_ne_zero : (2:k)≠0)

private theorem rankTwo_kernelRows {k : Type} [Field k] {n : ℕ} (M : Mat k n) (rank : M.rank=2) :
    ∃ i j : Fin n,(dotProductEquiv k _ (M.row i)).ker⊓(dotProductEquiv k _ (M.row j)).ker=M.mulVecLin.ker := by
  obtain ⟨a,b,det⟩ := (flagFrame_rank_iff_minor M 2).mp rank.ge
  let R := M.submatrix a id
  have live : 2≤R.rank := (flagFrame_rank_iff_minor R 2).mpr ⟨Function.Embedding.refl _,b,det⟩
  have eq : R.mulVecLin.ker=M.mulVecLin.ker := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · intro v hv
      exact funext fun i ↦ congrFun (show M*ᵥv=0 from hv) (a i)
    have rm := R.mulVecLin.finrank_range_add_finrank_ker
    have mm := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at rm mm
    omega
  refine ⟨a 0,a 1,?_⟩
  rw [←eq]
  ext x
  change (_ ∧ _) ↔ R*ᵥx=0
  exact ⟨fun ⟨p,q⟩ ↦ funext fun i ↦ by fin_cases i;exact p;exact q,
    fun hit ↦ ⟨congrFun hit 0,congrFun hit 1⟩⟩

/-- The two normals come from a short rank-two member and have polynomial
height even when its binary quadratic does not split over the number field. -/
theorem lowPolarSpace_shortBinaryNormals (K : Type) [Field K] [NumberField K] (n j : ℕ)
    (hn : 0<n) (hj : 0<j) : ∃ C≥(1:ℝ),∀ (F : Poly K n) (S : Submodule K (Vec K n)),
    F.IsHomogeneous 3 → (S:Set _)⊆singularCone F → finrank K S=j → (∀ v∈S,(hessian F v).rank≤2) →
    (∃ v∈S,2≤(hessian F v).rank) → (∃ H,invariantSection F H S) ∨
      ∃ (T : Submodule K (Vec K n)) (a b : Vec K n), finrank K T+2=n ∧ S≤pencilTangentRadical F T ∧
        (dotProductEquiv K _ a).ker⊓(dotProductEquiv K _ b).ker=T ∧
        Height.mulHeight a≤C*coeffHeight F*planeHeight S ∧ Height.mulHeight b≤C*coeffHeight F*planeHeight S := by
  obtain ⟨c,cu,choose⟩ := shortHessian_rankWitness K n j 2 hj (by decide)
  obtain ⟨p,pp,pol⟩ := cubicPolar_coefficientHeight K n hn
  let q (i : Fin n × Fin n) : Poly K n →ₗ[K] K := (LinearMap.proj i.2).comp ((LinearMap.proj i.1).comp (quadricHessian K n))
  obtain ⟨d,du,entries⟩ := fixedPolynomialFunctionals_height q 2
  let C := d*max 1 p*c
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le du (le_max_left ..)) cu,?_⟩
  intro F S hom sing dim low existsRank
  obtain ⟨u,hu,high,price⟩ := choose F S hom dim existsRank
  rcases lowPolarSpace_kernelAlternative hom S sing low u hu high with inv|rad
  · exact Or.inl inv
  let M := hessian F u
  have rank := high.antisymm' (low u hu)
  obtain ⟨i,j,ker⟩ := rankTwo_kernelRows M rank
  have dimK := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,show M.rank=2 from rank,Nat.add_comm] at dimK
  have heights (s : Fin n) : Height.mulHeight (M.row s)≤C*coeffHeight F*planeHeight S := by
    let Q := polar F u
    have h := entries Q (cubicPolar_homogeneous hom u).totalDegree_le
    have row := Height.mulHeight_comp_le (fun i : Fin n ↦ (s,i)) (fun i ↦ q i Q)
    have same : M=quadricHessian K n Q := (cubicHessianMap_apply hom u).symm
    rw [same]
    apply row.trans (h.trans ?_)
    calc d*coeffHeight Q ≤ d*(p*coeffHeight F*Height.mulHeight u) := mul_le_mul_of_nonneg_left (pol F u hom) (zero_le_one.trans du)
         _ ≤ d*(max 1 p*coeffHeight F*(c*planeHeight S)) :=
           mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 p)
             (Height.mulHeight_pos _).le) price (Height.mulHeight_pos _).le
               (mul_nonneg (zero_le_one.trans (le_max_left ..)) (Height.mulHeight_pos _).le)) (zero_le_one.trans du)
         _ = C*coeffHeight F*planeHeight S := by dsimp [C];ring
  exact Or.inr ⟨M.mulVecLin.ker,M.row i,M.row j,dimK,rad,ker,heights i,heights j⟩

/-- Uniform original-box bound. The first height budget counts occupied
classes modulo S, and the second supplies a pair of independent directions
when the system has a common factor. -/
theorem lowPolarSpace_zeroBox (K : Type) [Field K] [NumberField K] (n j : ℕ) (hn : 9≤n) (hj : 2≤j)
    (D η : ℝ) (du : 1≤D) (pos : 0<η) : ∃ C>(0:ℝ),∀ (F : Poly K n) (S : Submodule K (Vec K n)) (B : ℝ),
    geoForm 3 F → singularCodim F 3 → 2≤B → coeffHeight F≤B → shortFree F B →
    finrank K S=j → (S:Set _)⊆singularCone F → planeHeight S≤D*B^(j-2) → planeHeight S≤D*B^((j:ℝ)/2) →
    (∀ h∈S,(hessian F h).rank≤2) → (∃ h∈S,2≤(hessian F h).rank) →
    CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨c,cu,choose⟩ := lowPolarSpace_shortBinaryNormals K n j (by omega) (by omega)
  let E := max (c*D) ((j:ℝ)+1)
  have de : D≤E := (le_mul_of_one_le_left (zero_le_one.trans du) cu).trans (le_max_left ..)
  have eu := du.trans de
  obtain ⟨s,sp,sectionCount⟩ := linearSection_pair_zeroBox K n hn D η du pos
  obtain ⟨b,bp,classes⟩ := binaryRadical_classPoints K n (by omega) E η eu pos
  refine ⟨max s b,sp.trans_le (le_max_left ..),?_⟩
  intro F S B geo cod two coeff free dim sing price half low high
  have one : 1≤B := by linarith
  have scale := Real.rpow_nonneg (zero_le_one.trans one) ((n:ℝ)-2+η)
  rcases choose F S geo.1 sing dim low high with ⟨H,inv⟩|⟨T,a,v,td,rad,ker,ah,vh⟩
  · have normal : ¬singularCodim F 1 := by
      obtain ⟨i,di,hi⟩ := cod
      rintro ⟨j,dj,hj⟩
      have eq : i=j := by exact_mod_cast di.symm.trans dj
      omega
    exact (sectionCount F H S B geo normal two coeff free inv (dim ▸ hj) (dim ▸ half)
      (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 sing x u v hu hv)).weaken
        (mul_le_mul_of_nonneg_right (le_max_left ..) scale)
  have broad : B≤B^E := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le one eu)
  have fh := coeff.trans (broad.trans (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans one) _) eu))
  have exponent : (j:ℝ)/2+1≤E :=
    (show (j:ℝ)/2+1≤j+1 by linarith [Nat.cast_nonneg (α:=ℝ) j]).trans (le_max_right ..)
  have cost : c*coeffHeight F*planeHeight S≤E*B^E := calc
    _ ≤ c*B*(D*B^((j:ℝ)/2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left coeff (zero_le_one.trans cu)) half
        (Height.mulHeight_pos _).le (mul_nonneg (zero_le_one.trans cu) (zero_le_one.trans one))
    _ = (c*D)*B^((j:ℝ)/2+1) := by rw [Real.rpow_add_one (by linarith : B≠0)];ring
    _ ≤ _ := mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le one exponent)
      (Real.rpow_nonneg (zero_le_one.trans one) _) (zero_le_one.trans eu)
  have all := classes F S S T a v B (zeroBox F B) geo cod two free Set.Subset.rfl sing (dim ▸ hj)
    (dim ▸ price.trans (mul_le_mul_of_nonneg_right de (by positivity))) le_rfl rad td ker (ah.trans cost) (vh.trans cost) fh
  apply (all.subset (S:=zeroBox F B) (fun x hx ↦ ⟨hx,Submodule.span_le.mpr ?_⟩)).weaken
    (mul_le_mul_of_nonneg_right (le_max_right ..) scale)
  rintro _ ⟨y,⟨_,eq⟩,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ y x).trans (sub_eq_zero.mpr eq))

/-- The same bound at the relative projective height, with the short-vector
radius fixed before the equation. -/
theorem lowPolarSpace_projective (K : Type) [Field K] [NumberField K] (n j : ℕ) (hn : 9≤n) (hj : 2≤j)
    (D : ℝ) (du : 1≤D) :
    ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ coeffHeight F≤B ∧ shortFree F (M*B) ∧
      ∃ S : Submodule K (Vec K n), finrank K S=j ∧ (S:Set _)⊆singularCone F ∧
        planeHeight S≤D*B^(j-2) ∧ planeHeight S≤D*B^((j:ℝ)/2) ∧
        (∀ h∈S,(hessian F h).rank≤2) ∧ ∃ h∈S,2≤(hessian F h).rank) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨R,ru,project⟩ := projectiveBoxInCoordinates I
  refine ⟨R,ru,fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := lowPolarSpace_zeroBox K n j hn hj D ε du ep
  have rp := zero_lt_one.trans_le ru
  refine ⟨C*R^((n:ℝ)-2+ε),mul_pos cp (Real.rpow_pos_of_pos rp _),?_⟩
  rintro F geo B two ⟨cod,coeff,free,S,dim,sing,price,half,low,high⟩
  have bp : 0<B := by linarith
  have grow := le_mul_of_one_le_left bp.le ru
  have raw := count F S (R*B) geo cod (two.trans grow) (coeff.trans grow) free dim sing
    (price.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le grow _) (zero_le_one.trans du)))
    (half.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow (by positivity)) (zero_le_one.trans du))) low high
  have points := project F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans
    (raw.2.trans_eq (by rw [Real.mul_rpow rp.le bp.le,←mul_assoc]))⟩

end DimensionGrowth
