/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementScaling
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointReductionTests
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionTests
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFibreComplexity
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicGoodReductions

/-! Uniform projective pieces for the actual exceptional displacements of the polar pencil
estimates in singular codimension four. The fibre tests include singularities at infinity.
Homogenization is performed on each displacement pivot; no invariance under dilation by zero is
required. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

private theorem midpointFibre_equations {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) :
    ∃ (s : ℕ) (G : Fin s → Poly (Poly R n) (n+1)),∀ (k : Type) [Field k] (φ : R →+* k),
      (4:k)≠0 → ∀ h : Vec k n,chartFibreAt φ h 1 G=singularCI (midpoint (map φ F) h) := by
  let A := Poly R n
  let c : R →+* A := C
  let M := integralMidpoint (map c F) (X : Fin n → A)
  obtain ⟨s,G,realize⟩ := singularSystemEquations M
  refine ⟨s,G,?_⟩
  intro k _ φ four h
  let ev := eval₂Hom φ h
  have comp : ev.comp c=φ := RingHom.ext (fun _ ↦ eval₂_C ..)
  have point : ev ∘ X=h := funext (fun i ↦ eval₂_X ..)
  have pol : map ev (map c F)=map φ F := by rw [map_map,comp]
  have forms := integralMidpoint_map ev four (map c F) (X : Fin n → A)
  rw [point,pol] at forms
  exact (realize k ev).trans ((congrArg singularCI forms).trans (singularCI_commonScalar four _))

/-- A bound independent of the field, cubic coefficients and jump
threshold for the exceptional displacements in the original coordinates. -/
theorem exceptionalT_complexity (n : ℕ) : ∃ c,∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k n),
    (4:k)≠0 → F.totalDegree≤3 → ∀ b,complexity (exceptionalT F b) c := by
  let U : Poly (Poly ℤ (FlagParameters n)) n := flagCubicModel X
  obtain ⟨s,G,realize⟩ := midpointFibre_equations U
  obtain ⟨c,cover⟩ := fibreDimensionPredicate_complexity 1 G
  let d := n+3+1
  refine ⟨d+c+d*c,?_⟩
  intro k _ _ F four deg b
  let t (i : Fin (FlagParameters n)) := F.coeff ((Fintype.equivFin (flagCubicExponents n)).symm i).val
  let φ := (aeval t : _ →ₐ[ℤ] k).toRingHom
  have model : map φ U=F := smoothCubic_originalFamily F deg
  let P (v : WithBot ℕ∞) := (b+3:ℕ)≤v
  have strat : complexity {h | P (affineDim (singularCI (midpoint F h)))} c := by
    simpa only [realize k φ four,model] using cover k φ P
  let O : Chart k n := ⟨[F],[]⟩
  have cb : O.bounded 3 := by
    refine ⟨by simp [O],?_⟩
    simpa [O] using deg
  have zero : O.carrier={h | eval h F=0} := by ext; simp [O,Chart.carrier]
  exact (zero ▸ Chart.complexity_carrier cb).inter strat

private theorem cone_chart_pieces {k : Type} [Field k] [IsAlgClosed k] {N b : ℕ} (S : Set (Vec k (N+1)))
    (cb : complexity S b) (h : Fin (N+1)) (scale : ∀ c : k,c≠0 → ∀ z∈S,c • z∈S) :
    ∃ l : List (Ideal (Poly k (N+1)) × ℕ × ℕ),(l.map (fun t ↦ t.2.2)).sum≤b*(b+1)^b ∧
      (∀ t∈l,vanishingIdeal k S≤t.1 ∧ IsProjectiveIdeal t.1 ∧ 0<t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2) ∧
      ∀ z∈S,z h≠0 → ∃ t∈l,z∈zeroLocus k t.1 := by
  classical
  obtain ⟨_,parts,len,bounded,union⟩ := cb
  let good (t : Ideal (Poly k (N+1)) × ℕ × ℕ) :=
    vanishingIdeal k S≤t.1 ∧ IsProjectiveIdeal t.1 ∧ 0<t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2
  have assemble (s : List (Chart k (N+1))) (hs : ∀ U∈s,U∈parts) :
      ∃ l : List (Ideal (Poly k (N+1)) × ℕ × ℕ),(l.map (fun t ↦ t.2.2)).sum≤s.length*(b+1)^b ∧
        (∀ t∈l,good t) ∧ ∀ z : Vec k (N+1),z h≠0 → (∃ U∈s,(z h)⁻¹ • z∈U.carrier) →
          ∃ t∈l,z∈zeroLocus k t.1 := by
    induction s with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons U s ih =>
      have mem := hs U List.mem_cons_self
      obtain ⟨l,deg,props,cover⟩ := chart_degreePieces (k:=k) U (bounded U mem) h S (by
        intro z nz hz
        have normalized : (z h)⁻¹ • z∈S := by rw [union]; exact ⟨U,mem,hz⟩
        simpa [smul_smul,nz] using scale (z h) nz _ normalized)
      obtain ⟨l',deg',props',cover'⟩ := ih (fun V hv ↦ hs V (List.mem_cons_of_mem _ hv))
      refine ⟨l++l',?_,?_,?_⟩
      · rw [List.map_append,List.sum_append,List.length_cons,Nat.succ_mul,Nat.add_comm (s.length*_)]
        exact Nat.add_le_add deg deg'
      · intro t ht
        rcases List.mem_append.mp ht with old|rest
        · obtain ⟨v,p,o,dd,_⟩ := props t old
          exact ⟨v,p,o,dd⟩
        · exact props' t rest
      · rintro z nz ⟨V,hV,hz⟩
        rcases List.mem_cons.mp hV with rfl|hv
        · obtain ⟨t,ht,mt⟩ := cover _ nz hz
          exact ⟨t,List.mem_append_left _ ht,mt⟩
        · obtain ⟨t,ht,mt⟩ := cover' _ nz ⟨V,hv,hz⟩
          exact ⟨t,List.mem_append_right _ ht,mt⟩
  obtain ⟨l,deg,props,cover⟩ := assemble parts (fun _ hU ↦ hU)
  refine ⟨l,deg.trans (Nat.mul_le_mul_right _ len),props,?_⟩
  intro z hz nz
  have normalized := scale (z h)⁻¹ (inv_ne_zero nz) z hz
  rw [union] at normalized
  exact cover z nz normalized

/-- Cover a constructible cone off its origin by projective varieties
lying in its closure, with their total degree bounded
by the chart complexity and the number of original coordinates. -/
theorem constructibleCone_nonzeroDegreeCover {k : Type} [Field k] [IsAlgClosed k] {N b : ℕ}
    (S : Set (Vec k (N+1))) (cb : complexity S b) (scale : ∀ c : k,c≠0 → ∀ z∈S,c • z∈S) :
    ∃ l : List (Ideal (Poly k (N+1)) × ℕ × ℕ),(l.map (fun t ↦ t.2.2)).sum≤(N+1)*(b*(b+1)^b) ∧
      (∀ t∈l,vanishingIdeal k S≤t.1 ∧ IsProjectiveIdeal t.1 ∧ 0<t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2) ∧
      ∀ z∈S,z≠0 → ∃ t∈l,z∈zeroLocus k t.1 := by
  classical
  choose L deg props cover using fun j ↦ cone_chart_pieces S cb j scale
  let I := List.ofFn (fun i : Fin (N+1) ↦ i)
  let cap := b*(b+1)^b
  have sum (s : List (Fin (N+1))) : ((s.flatMap L).map (fun t ↦ t.2.2)).sum≤s.length*cap := by
    induction s with
    | nil => simp
    | cons j s ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.succ_mul,Nat.add_comm (s.length*_)]
      exact Nat.add_le_add (deg j) ih
  refine ⟨I.flatMap L,by simpa [I] using sum I,?_,?_⟩
  · intro t ht
    obtain ⟨j,_,inL⟩ := List.mem_flatMap.mp ht
    exact props j t inL
  · intro z hz nz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    obtain ⟨t,mem,h⟩ := cover j z hz hj
    exact ⟨t,List.mem_flatMap.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,mem⟩,h⟩

/-- The total degree of the exceptional-direction pieces is uniform
in the cubic and threshold and may be fixed even before the field.
Every listed prime defines a piece of the geometric closure. -/
theorem exceptionalT_projectiveCover (n : ℕ) (hn : 0<n) :
    ∃ M : ℕ,∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k n), (4:k)≠0 → F.IsHomogeneous 3 → ∀ b,
      let S := exceptionalT F b
      ∃ l : List (Ideal (Poly k n) × ℕ × ℕ),(l.map (fun t ↦ t.2.2)).sum≤M ∧
        (∀ t∈l,vanishingIdeal k S≤t.1 ∧ IsProjectiveIdeal t.1 ∧ 0<t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2) ∧
        ∀ z∈S,z≠0 → ∃ t∈l,z∈zeroLocus k t.1 := by
  cases n with
  | zero => omega
  | succ N =>
    obtain ⟨b,comp⟩ := exceptionalT_complexity (N+1)
    refine ⟨(N+1)*(b*(b+1)^b),?_⟩
    intro k _ _ F four hom d
    exact constructibleCone_nonzeroDegreeCover _ (comp k F four hom.totalDegree_le d)
      (fun c nc z hz ↦ (exceptionalT_smul_iff hom nc z d).mpr hz)

end DimensionGrowth
