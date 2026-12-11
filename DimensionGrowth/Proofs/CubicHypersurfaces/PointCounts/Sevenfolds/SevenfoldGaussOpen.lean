/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussLinearSpaceFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldTangentCuts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldPlaneFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.Degrees

/-! For a cubic sevenfold with large Gauss image a homogeneous proper cut
contains all projective five-spaces on the cubic. The construction bounds
the dimension of the locus of large Gauss fibres, then pulls a bounded
coordinate relation back to the original hypersurface. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The graph is the image of the vector hypersurface times one scalar
parameter. This gives uniform complexity and dimension at most nine. -/
theorem sevenfoldGaussGraph_bounds :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k 9),
      F.IsHomogeneous 3 → F ≠ 0 → complexity (scaledGaussGraph F) b ∧ dimAtMost (scaledGaussGraph F) 9 := by
  obtain ⟨b,images⟩ := parametrizedImage_complexity 9 1 18 13 3
  refine ⟨b,?_⟩
  intro k _ _ F hom nf
  let Z := {x : Vec k 9 | eval x F = 0}
  let U : Chart k 9 := ⟨[F],[]⟩
  have cz : complexity Z 13 := by
    have eq : Z = U.carrier := by ext; simp [Z,U,Chart.carrier]
    exact eq ▸ Chart.complexity_carrier (n := 9) (b := 3)
      ⟨by simp [U],fun G h ↦ (List.mem_singleton.mp (by simpa [U] using h)) ▸ hom.totalDegree_le⟩
  let tail (i : Fin 9) : Poly k (9+1) := X (i.castAdd 1)
  let head (i : Fin 9) : Poly k (9+1) := X (Fin.natAdd 9 (0 : Fin 1)) * rename (Fin.castAdd 1) (pderiv i F)
  let out := Fin.append head tail
  have value (x : Vec k 9) (u : Vec k 1) :
      (fun i ↦ eval (Fin.append x u) (out i)) = Fin.append (u 0 • gradientAt F x) x := by
    funext i
    cases i using Fin.addCases (m := 9) (n := 9) with
    | left j =>
      simp only [out,Fin.append_left,head,map_mul,eval_X,Fin.append_right,eval_rename]
      rw [show Fin.append x u ∘ Fin.castAdd 1 = x from funext fun _ ↦ Fin.append_left ..]
      rfl
    | right j => simp only [out,Fin.append_right,tail,eval_X,Fin.append_left]
  have eq : scaledGaussGraph F = parametrizedImage Z out := by
    ext z
    let x := z ∘ Fin.natAdd 9
    let y := z ∘ Fin.castAdd 9
    have parts : Fin.append y x = z := Fin.append_castAdd_natAdd
    constructor
    · rintro ⟨hx,a,hy⟩
      exact ⟨x,hx,fun _ ↦ a,(value x (fun _ ↦ a)).trans ((congrArg (fun w ↦ Fin.append w x) hy.symm).trans parts)⟩
    · rintro ⟨w,hw,u,rfl⟩
      rw [value,mem_scaledGaussGraph]
      exact ⟨hw,u 0,rfl⟩
  rw [eq]
  refine ⟨images k Z out cz ?_,dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension Z out).trans ?_)⟩
  · intro i
    cases i using Fin.addCases (m := 9) (n := 9) with
    | left j =>
      rw [show out (j.castAdd 9) = head j from Fin.append_left ..]
      exact (totalDegree_mul ..).trans (Nat.add_le_add (by simp) ((totalDegree_rename_le ..).trans
        (show (pderiv j F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))
    | right j => simp only [out,Fin.append_right,tail,totalDegree_X]; decide
  · exact add_le_add (affineDim_le_of_dimAtMost (hypersurface_dimAtMost nf)) (le_refl 1)

/-- The normal of every point on a contained five-space has a large fibre.
On a six-coordinate dense projection of the Gauss cone, a bounded equation
for these normals pulls back to a proper cut of the cubic. -/
theorem sevenfoldGauss_fiveSpaceCut :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 9),
      F.IsHomogeneous 3 → Irreducible F → 6 ≤ affineDim (gaussCone F) →
      ∃ (r : ℕ) (H : Poly k 9), 0 < r ∧ r ≤ D ∧ H.IsHomogeneous r ∧ ¬F ∣ H ∧
        sevenfoldAvoidsFiveSpaces F {x | eval x H ≠ 0} := by
  classical
  obtain ⟨b,graphs⟩ := sevenfoldGaussGraph_bounds
  obtain ⟨c,large⟩ := largeFibreCover 9 9 b 5 3
  obtain ⟨d,relations⟩ := uniform_coordinate_relations c 9 6
  refine ⟨2*d+1,?_⟩
  intro k _ _ _ F hom irr gauss
  obtain ⟨comp,dim⟩ := graphs k F hom irr.ne_zero
  obtain ⟨Y,cy,dy,fibres⟩ := large k _ comp dim
  have big : ¬dimAtMost (gaussCone F) 5 := fun h ↦ (by decide : ¬ (6:WithBot ℕ∞) ≤ 5)
    (gauss.trans (affineDim_le_of_dimAtMost h))
  obtain ⟨cols,dense⟩ := exists_dense_coordinate_projection _ big
  obtain ⟨P,np,deg,onY⟩ := relations k Y 5 cy dy (by decide) cols
  obtain ⟨y,hy,ny⟩ : ∃ y ∈ gaussCone F, eval (y ∘ cols) P ≠ 0 := by
    by_contra! z
    exact np (dense P z)
  obtain ⟨w,wF,_,a,normal⟩ := hy
  let g (i) := C a * pderiv (cols i) F
  let G := aeval g P
  have val (x : Vec k 9) : eval x G = eval ((a • gradientAt F x) ∘ cols) P := by
    change aeval (R := k) x (aeval g P) = _
    rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
    rw [show (fun i ↦ aeval (R := k) x (g i)) = (a • gradientAt F x) ∘ cols from
      funext fun i ↦ by simp [g,gradientAt]]
  have good : eval w G ≠ 0 := by
    rw [val]
    exact (show y = a • gradientAt F w from funext normal) ▸ ny
  have cap : G.totalDegree ≤ 2*d := (totalDegree_aeval_le (D := 2) P (fun i _ ↦
    (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using
      (show (pderiv (cols i) F).IsHomogeneous 2 from hom.pderiv).totalDegree_le))).trans
      ((Nat.mul_le_mul_right 2 deg).trans_eq (Nat.mul_comm d 2))
  have choice : ∃ t ∈ Finset.range (G.totalDegree+1), eval w (homogeneousComponent t G) ≠ 0 := by
    by_contra! zero
    apply good
    conv_lhs => rw [← sum_homogeneousComponent G]
    rw [map_sum,Finset.sum_eq_zero zero]
  obtain ⟨t,ht,nt⟩ := choice
  let H := homogeneousComponent t G
  have lower : ¬ F ∣ H := by
    rintro ⟨T,eq⟩
    exact nt (show eval w H = 0 by rw [eq,map_mul,wF,zero_mul])
  have linear : ¬ F ∣ X (0 : Fin 9) := by
    intro h
    have size := totalDegree_le_of_dvd_of_isDomain h (X_ne_zero (R := k) _)
    rw [hom.totalDegree irr.ne_zero,totalDegree_X] at size
    omega
  refine ⟨t+1,H * X 0,Nat.succ_pos _,by have := Finset.mem_range.mp ht; omega,
    (homogeneousComponent_isHomogeneous ..).mul (isHomogeneous_X ..),
    fun h ↦ (irr.prime.dvd_or_dvd h).elim lower linear,?_⟩
  intro U rk van x hx onU
  let I := vanishingIdeal k (U : Set (Vec k 9))
  have inI : G ∈ I := fun z hz ↦ (val z).trans (onY _ (fibres (fiveSpace_largeGaussFibre hom U rk van hz a)))
  have rU : finrank k U = (finrank k U-1)+1 := by omega
  have hI := (subspaceIdeal_dimension U rU).1.1 G inI t
  exact hx (show eval x (H * X 0) = 0 by rw [map_mul,show eval x H = 0 from hI x onU,zero_mul])

/-- A single principal open avoids all contained five-spaces. The complement
is counted on the original cubic over K even when the cut is only geometric. -/
theorem sevenfoldGaussOpen_height (K : Type) [Field K] [NumberField K] :
    ∃ (b : ℕ) (C : ℝ), 0 < C ∧ ∀ F : Poly K 9, geoForm 3 F → 6 ≤ affineDim (gaussCone (geometric F)) →
      ∃ O : Set (Vec (Alg K) 9), complexity O b ∧ sevenfoldAvoidsFiveSpaces (geometric F) O ∧
        ∀ B ≥ (1:ℝ), CardBound {p ∈ atHeight (hypersurface F) B | extendVec (algebraMap K (Alg K)) p.rep ∉ O}
          (C*B^7) := by
  obtain ⟨D,cut⟩ := sevenfoldGauss_fiveSpaceCut
  obtain ⟨C,hC,count⟩ := properCubicSection_height_count K 6 D
  refine ⟨9+(D+1)+1,C,hC,?_⟩
  intro F geo gauss
  obtain ⟨r,H,pos,cap,hH,proper,avoid⟩ := cut (Alg K) _ (geo.1.map _) geo.2 gauss
  let U : Chart (Alg K) 9 := ⟨[],[H]⟩
  have eq : {x | eval x H ≠ 0} = U.carrier := by ext; simp [U,Chart.carrier]
  have bounded : U.bounded (D+1) := by
    refine ⟨by simp [U],?_⟩
    intro G hG
    obtain rfl : G = H := by simpa [U] using hG
    exact hH.totalDegree_le.trans (cap.trans (Nat.le_succ _))
  refine ⟨_,eq ▸ Chart.complexity_carrier bounded,avoid,?_⟩
  intro B hB
  apply (count _ H r (geo.1.map _) geo.2 hH pos cap proper B hB).subset
  rintro p ⟨⟨onF,height⟩,out⟩
  exact ⟨⟨(MvPolynomial.map_eval _ p.rep F).symm.trans
    ((show eval p.rep F = 0 from onF) ▸ map_zero _),not_not.mp out⟩,height⟩

end DimensionGrowth
