/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldTsenZeros
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! The moving-pencil endpoint deletes the scalar hyperplane and the
geometric root lines of the binary quartic H det(M).  Its geometric
hyperplanes may be repeated or conjugate over the residue field. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightPair
variable {k : Type} [Field k]

def normalProjection (k : Type) [Field k] : Vec k 8 →ₗ[k] Vec k 2 :=
  LinearMap.funLeft k k (![3,4] : Fin 2 → Fin 8)

/-- The geometric endpoint, defined by the original ground-field
coefficients even when the binary quartic does not split there. -/
def endpointOpen (P : Pencil k 2) (H : Poly k 2) : Set (Vec (Alg k) 8) :=
  {x | x 5≠0 ∧ eval (normalProjection (Alg k) x) (geometric (directionDivisor P H))≠0}

/-- This geometric open on residue points gives exactly the endpoint
test used in the original centred sums. -/
theorem endpointOpen_grid (P : Pencil k 2) (H : Poly k 2) (x : Vec k 8) :
    geomGrid (endpointOpen P H) x ↔ onOpen P H (back (m:=3) x) := by
  let ι := algebraMap k (Alg k)
  have coords : normalProjection (Alg k) (extendVec ι x)=ι ∘ normal (back (m:=3) x) := by funext i; fin_cases i <;> rfl
  change (ι (x 5)≠0 ∧ eval (normalProjection (Alg k) (extendVec ι x)) (map ι (directionDivisor P H))≠0) ↔ _
  rw [coords,←MvPolynomial.map_eval,directionDivisor_eval]
  simp [onOpen,back,ι]

/-- The zero cone of a homogeneous binary quartic over an algebraically closed field
is the union of at most four geometric lines, also at the origin. -/
theorem binaryQuartic_rootLines {K : Type} [Field K] [IsAlgClosed K] {D : Poly K 2}
    (hom : D.IsHomogeneous 4) (nz : D≠0) :
    ∃ S : Finset (Point K 2), S.card≤4 ∧ ∀ t : Vec K 2, eval t D=0 ↔ ∃ γ∈S,t∈γ.submodule := by
  obtain ⟨finite,lim⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0) hom nz (by decide))
  rw [idealPoints_span_form] at finite lim
  let S := finite.toFinset
  have mk {t : Vec K 2} (nt : t≠0) : Projectivization.mk K t nt ∈ S ↔ eval t D=0 := by
    rw [show Projectivization.mk K t nt∈S ↔ Projectivization.mk K t nt∈hypersurface D from finite.mem_toFinset]
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K t nt
    change (a:K) • t=(Projectivization.mk K t nt).rep at rep
    change eval (Projectivization.mk K t nt).rep D=0 ↔ _
    rw [←rep,hom.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ a.ne_zero)]
  have origin : eval (0 : Vec K 2) D=0 := by simpa using hom.eval_smul (0:K) 0
  obtain ⟨v,nv,root⟩ := FunctionFieldTsen.exists_nonzero_common_zero (fun _ : Fin 1 ↦ D) (fun _ ↦ origin) (by simp)
  refine ⟨S,by simpa only [S,←Set.ncard_eq_toFinset_card] using lim,?_⟩
  intro t
  constructor
  · intro zero
    by_cases nt : t=0
    · exact ⟨_,(mk nv).mpr (root 0),nt ▸ Submodule.zero_mem _⟩
    · exact ⟨_,(mk nt).mpr zero,Submodule.mem_span_singleton_self _⟩
  · rintro ⟨γ,hγ,mem⟩
    rw [γ.submodule_eq,Submodule.mem_span_singleton] at mem
    obtain ⟨a,rfl⟩ := mem
    have val : eval γ.rep D=0 := finite.mem_toFinset.mp hγ
    rw [hom.eval_smul,val,mul_zero]

/-- The marked hyperplane is exactly ξ=0. There are at most four
additional geometric root hyperplanes, counted without multiplicities. -/
theorem endpointOpen_admissible (P : Pencil k 2) (reg : P.regular) (H : Poly k 2)
    (hom : H.IsHomogeneous 2) (nz : H≠0) :
    admissibleOpen (baseSpace (coordinateHyperplane k (5 : Fin 8))) (endpointOpen P H) 13 := by
  let K := Alg k
  let ι := algebraMap k K
  let D := directionDivisor P H
  let G := geometric D
  have hG : G.IsHomogeneous 4 := (directionDivisor_homogeneous P H hom).map ι
  obtain ⟨p,unit⟩ := reg
  have pd : (pencilPolynomial P).det≠0 := fun z ↦ unit (by
    have v := congrArg (eval p) z
    rw [RingHom.map_det,Pencil.eval_matrix,map_zero] at v
    exact v)
  have nG : G≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr (mul_ne_zero nz pd)
  obtain ⟨S,cap,roots⟩ := binaryQuartic_rootLines hG nG
  let N := normalProjection K
  let span (γ : Point K 2) := γ.submodule.comap N
  let W := coordinateHyperplane K (5 : Fin 8)
  let V := W::S.toList.map span
  have onto : Function.Surjective N := by
    intro t; refine ⟨![0,0,0,t 0,t 1,0,0,0],?_⟩; funext i; fin_cases i <;> rfl
  have dims := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dims
  have cod (γ : Point K 2) : finrank K (span γ)+1=8 := by
    have dim := quotientComap_finrank N onto γ.submodule
    rw [γ.finrank_submodule] at dim
    change finrank K (γ.submodule.comap N)+1=8
    omega
  let B : Poly K 8 := rename (![3,4] : Fin 2 → Fin 8) G
  let U : Chart K 8 := ⟨[],[X 5,B]⟩
  have deg : B.totalDegree≤4 := (totalDegree_rename_le ..).trans hG.totalDegree_le
  have bounded : U.bounded 4 := by simp [U,Chart.bounded,deg]
  have carrier : U.carrier=endpointOpen P H := by
    ext x
    change x∈U.carrier ↔ x 5≠0 ∧ eval (N x) G≠0
    simp [U,B,Chart.carrier,eval_rename,N,normalProjection]
    intro _; rfl
  rw [coordinateHyperplane_baseSpace]
  refine ⟨carrier ▸ Chart.complexity_carrier bounded,V,List.mem_cons_self,by simp [V];omega,?_,?_,?_⟩
  · intro T hT
    rcases List.mem_cons.mp hT with rfl|hT
    · exact coordinateHyperplane_dim K _
    · obtain ⟨γ,_,rfl⟩ := List.mem_map.mp hT
      exact cod γ
  · ext x
    change (x 5≠0 ∧ eval (N x) G≠0) ↔ (∀ T∈V,x∉T)
    simp only [ne_eq,roots]
    simp [V,W,coordinateHyperplane,span]
    intro _; rfl
  · intro σ x
    have fixed : σ.toRingHom.comp ι=ι := RingHom.ext σ.commutes
    have poly : map σ.toRingHom G=G := by change map σ.toRingHom (map ι D)=_; rw [MvPolynomial.map_map,fixed]; rfl
    have n : N (extendVec σ.toRingHom x)=σ.toRingHom ∘ N x := by funext i; fin_cases i <;> rfl
    change (σ (x 5)≠0 ∧ eval (N (extendVec σ.toRingHom x)) G≠0) ↔ (x 5≠0 ∧ eval (N x) G≠0)
    rw [n,←show map σ.toRingHom G=G from poly,←MvPolynomial.map_eval,poly]
    simp

/-- A rational change of frame and all original vertex coordinates may
be incorporated in one quotient map, with the same two endpoint tests. -/
theorem endpointOpen_original {n : ℕ} (L : Vec k n →ₗ[k] Vec k 8) (onto : Function.Surjective L)
    (P : Pencil k 2) (reg : P.regular) (H : Poly k 2) (hom : H.IsHomogeneous 2) (nz : H≠0) :
    let Q := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
    admissibleOpen (baseSpace ((coordinateHyperplane k (5 : Fin 8)).comap L)) (Q ⁻¹' endpointOpen P H) (n+13) ∧
      ∀ x : Vec k n,geomGrid (Q ⁻¹' endpointOpen P H) x ↔ onOpen P H (back (m:=3) (L x)) := by
  intro Q
  rw [baseSpace_quotientComap L onto]
  refine ⟨admissibleOpen_quotientPreimage L (endpointOpen_admissible P reg H hom nz) (geometricQuotient_surjective L onto),?_⟩
  intro x
  change Q (extendVec (algebraMap k (Alg k)) x)∈endpointOpen P H ↔ _
  rw [show Q (extendVec (algebraMap k (Alg k)) x)=extendVec (algebraMap k (Alg k)) (L x) from geometricQuotient_extendVec L x]
  exact endpointOpen_grid P H _

end DimensionGrowth.MovingEightPair
