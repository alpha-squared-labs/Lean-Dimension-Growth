/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteLinearSectionRays
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FiniteProjectionGenericFibre
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection
import Mathlib.Algebra.MvPolynomial.Funext

/-! A generically invertible inner projection loses at least one unit
of embedded degree. The finite section includes the centre in addition
to all rays lifted from a general fibre of the image. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n m d a b : ℕ}

/-- For a linear section through the centre, representatives in one
nonzero fibre are pairwise nonproportional and distinct from the centre. -/
private theorem innerFibre_rayBudget (I : Ideal (Poly k n)) (proj : IsProjectiveIdeal I) (degree : DimDegree I d a)
    (pos : 0<a) (P : Vec k n →ₗ[k] Vec k m) {y : Vec k m} (ny : y≠0) (T : Finset (Vec k n))
    (points : ∀ x,x∈T ↔ x∈zeroLocus k I ∧ P x=y) {p : Vec k n} (on : p∈zeroLocus k I)
    (np : p≠0) (axis : P p=0) (centre : ∀ x∈zeroLocus k I,P x=0 → x∈k ∙ p) : T.card+1≤a := by
  classical
  let W := (k ∙ y).comap P
  have noCentre : p∉T := fun hp ↦ ny (((points p).mp hp).2.symm.trans axis)
  have full (x) (hx : x∈T) := (points x).mp hx
  have faithful {s t : k} (eq : s • y=t • y) : s=t := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ny
    exact mul_right_cancel₀ hi (congrFun eq i)
  have budget := finiteLinearSection_rayCount I proj degree pos W (insert p T) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|h
    · subst x
      exact ⟨on,by change P p∈k ∙ y; rw [axis]; exact Submodule.zero_mem _,np⟩
    · refine ⟨(full x h).1,by change P x∈k ∙ y; rw [(full x h).2]; exact Submodule.mem_span_singleton_self y,?_⟩
      rintro rfl
      exact ny ((full 0 h).2.symm.trans P.map_zero)) (by
    intro x hx z hz incl
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp incl
    rcases Finset.mem_insert.mp hx with rfl|xT
    · rcases Finset.mem_insert.mp hz with eq|mem
      · exact eq
      have impossible := (full _ mem).2
      rw [P.map_smul,axis,smul_zero] at impossible
      exact (ny impossible.symm).elim
    · rcases Finset.mem_insert.mp hz with eq|mem
      · have same := congrArg P eq
        rw [P.map_smul,(full x xT).2,axis] at same
        have zero : c=0 := faithful (same.trans (zero_smul k y).symm)
        exact (np (eq.symm.trans (by rw [zero,zero_smul]))).elim
      · have same := (full _ mem).2
        rw [P.map_smul,(full x xT).2] at same
        rw [faithful (same.trans (one_smul k y).symm),one_smul]) (by
    intro x hx hw
    obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (show P x∈k ∙ y from hw)
    by_cases hc : c=0
    · exact ⟨p,Finset.mem_insert_self ..,centre x hx (by simpa [hc] using eq.symm)⟩
    · have picked : c⁻¹ • x∈T := (points _).mpr ⟨homogeneous_zeroLocus_smul I proj.1 hx _,
        by rw [P.map_smul,←eq,inv_smul_smul₀ hc]⟩
      exact ⟨_,Finset.mem_insert_of_mem picked,Submodule.mem_span_singleton.mpr ⟨c,smul_inv_smul₀ hc x⟩⟩)
  simpa only [Finset.card_insert_of_notMem noCentre] using budget

/-- If a general image point has at least `r` distinct lifts in a finite
fibre, one unit of degree is spent at the centre and at least `r` units
are spent on each point of a general section of the image. -/
theorem innerProjection_fibreDegreeBound {r : ℕ} (I : Ideal (Poly k n)) (J : Ideal (Poly k m))
    (source : IsProjectiveIdeal I) (target : IsProjectiveIdeal J)
    (degI : DimDegree I d a) (degJ : DimDegree J d b) (pa : 0<a) (pb : 0<b)
    (L : Vec k n →ₗ[k] Vec k m) (p : Vec k n) (np : p≠0) (on : p∈zeroLocus k I)
    (axis : L.ker=k ∙ p) (image : ∀ x∈zeroLocus k I,L x∈zeroLocus k J)
    (B : Set (Vec k m)) (small : dimAtMost B d)
    (fibres : ∀ z∈zeroLocus k J,z∉B → ∃ A : Finset (Vec k n),
      (∀ x,x∈A ↔ x∈zeroLocus k I ∧ L x=z) ∧ r≤A.card) : b*r+1≤a := by
  classical
  obtain ⟨M,_,centre,_,_,finite⟩ := boundedFiniteProjection J target degJ pb
  let R := (M.map (Int.castRingHom k)).mulVecLin
  have cap := (linearImage_affineDim_le R B).trans (affineDim_le_of_dimAtMost small)
  obtain ⟨g,ng,van⟩ := coordinate_equation_of_dimension _ (dimAtMost_of_affineDim_le _ cap) (Nat.lt_succ_self d) id
  obtain ⟨D,nD,test⟩ := finiteProjection_genericDegreePoints J target degJ pb M centre
  obtain ⟨y,openY⟩ : ∃ y : Vec k (d+1),eval y (D*g*X 0)≠0 := by
    by_contra! zero
    exact mul_ne_zero (mul_ne_zero nD ng) (X_ne_zero 0) (MvPolynomial.funext fun _ ↦ (zero _).trans (map_zero _).symm)
  rw [map_mul,map_mul,eval_X] at openY
  have ny : y≠0 := fun h ↦ right_ne_zero_of_mul openY (congrFun h 0)
  have good (z : Vec k m) (eq : R z=y) : z∉B := fun hz ↦
    right_ne_zero_of_mul (left_ne_zero_of_mul openY) (by simpa using van y ⟨z,hz,eq⟩)
  let U := (finite y).1.toFinset
  have member (z) : z∈U ↔ z∈zeroLocus k J ∧ R z=y := (finite y).1.mem_toFinset
  obtain ⟨T,cardT,inside⟩ := test y (left_ne_zero_of_mul (left_ne_zero_of_mul openY))
  have lower : b≤U.card := cardT ▸ Finset.card_le_card (fun z hz ↦ (member z).mpr (inside z hz))
  choose fibre memF count using fun z : U ↦ fibres z.val ((member _).mp z.property).1 (good _ ((member _).mp z.property).2)
  let points := Finset.univ.biUnion fibre
  have list (x) : x∈points ↔ x∈zeroLocus k I ∧ (R.comp L) x=y := by
    constructor
    · intro hx
      obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨inside,atZ⟩ := (memF z x).mp hz
      exact ⟨inside,(congrArg R atZ).trans ((member _).mp z.property).2⟩
    · rintro ⟨hx,hit⟩
      let z : U := ⟨L x,(member _).mpr ⟨image _ hx,hit⟩⟩
      exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,(memF z x).mpr ⟨hx,rfl⟩⟩
  have sum : points.card = ∑ z : U, (fibre z).card := by
    apply Finset.card_biUnion
    intro z _ w _ different
    apply Finset.disjoint_left.mpr
    intro x hz hw
    exact different (Subtype.ext (((memF z x).mp hz).2.symm.trans ((memF w x).mp hw).2))
  have cap : b*r ≤ points.card := calc
    b*r ≤ U.card*r := Nat.mul_le_mul_right r lower
    _ = ∑ _ : U, r := by simp
    _ ≤ points.card := sum ▸ Finset.sum_le_sum (fun z _ ↦ count z)
  have lp : L p=0 := (show p∈L.ker from axis ▸ Submodule.mem_span_singleton_self p)
  have bound := innerFibre_rayBudget I source degI pa (R.comp L) ny points list on np
    ((congrArg R lp).trans R.map_zero) (fun x hx h ↦ axis ▸ (show x∈L.ker from centre _ (image _ hx) h))
  omega

/-- The degree drops strictly for a generically invertible inner projection
through a point of the source. -/
theorem innerProjection_imageDegree_lt (I : Ideal (Poly k n)) (J : Ideal (Poly k m))
    (source : IsProjectiveIdeal I) (target : IsProjectiveIdeal J)
    (degI : DimDegree I d a) (degJ : DimDegree J d b) (pa : 0<a) (pb : 0<b)
    (L : Vec k n →ₗ[k] Vec k m) (p : Vec k n) (np : p≠0) (on : p∈zeroLocus k I)
    (axis : L.ker=k ∙ p) (image : ∀ x∈zeroLocus k I,L x∈zeroLocus k J)
    (B : Set (Vec k m)) (small : dimAtMost B d)
    (inverse : ∀ z∈zeroLocus k J,z∉B → ∃! x,x∈zeroLocus k I ∧ L x=z) : b<a := by
  classical
  apply Nat.lt_of_succ_le
  have bound := innerProjection_fibreDegreeBound (r:=1) I J source target degI degJ pa pb L p np on axis image B small
  simp only [Nat.mul_one] at bound
  apply bound
  intro z hz good
  obtain ⟨x,hx,unique⟩ := inverse z hz good
  refine ⟨{x},fun y ↦ ⟨fun hy ↦ Finset.mem_singleton.mp hy ▸ hx,
    fun h ↦ Finset.mem_singleton.mpr (unique y h)⟩,by simp⟩

end DimensionGrowth
