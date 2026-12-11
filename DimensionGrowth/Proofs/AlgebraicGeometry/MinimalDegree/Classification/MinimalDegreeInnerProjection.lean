/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.InnerProjectionGenericFibres
import all DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Projection of a variety of minimal degree from a nonvertex point.
Counting all the geometric lifts in a general finite linear section
proves the degree drop and gives one point in the general fibre. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d δ : ℕ}

/-- The inner projection has minimal degree in its given image embedding,
with a unique geometric lift on a nonempty principal open. -/
theorem minimalDegree_innerProjection_fibres {S : Set (Vec k (n+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d (δ+1)) (ambient : d+δ=n) (pos : 1≤δ)
    (centre : Pi.single 0 1∈S)
    (nonvertex : ∃ x∈S, ∃ t : k, Fin.cons t (Fin.tail x)∉S) :
    let J := vanishingIdeal k (Fin.tail '' S)
    let Z := zeroLocus k J
    closedCone Z ∧ (vanishingIdeal k Z).IsPrime ∧ Submodule.span k Z=⊤ ∧ coneDegree Z d δ ∧
      ∃ D : Poly k n,D∉J ∧ ∀ y∈Z,eval y D≠0 → ∃! x,x∈S ∧ Fin.tail x=y := by
  classical
  intro J Z
  let T := Fin.tail '' S
  let I := vanishingIdeal k S
  let L := LinearMap.funLeft k k (Fin.succ : Fin n → Fin (n+1))
  let p : Vec k (n+1) := Pi.single 0 1
  obtain ⟨pj,sp⟩ := innerProjection_imageGeometry prime span
  have inst : J.IsPrime := pj
  have same : vanishingIdeal k Z=J := IsPrime.vanishingIdeal_zeroLocus J
  have cone : closedCone Z := by
    refine ⟨by change zeroLocus k _=zeroLocus k J; rw [same],?_⟩
    intro u y hy f hf
    let M := u • LinearMap.id (R:=k) (M:=Vec k n)
    have h : linearPullback M f∈J := by
      rintro _ ⟨x,hx,rfl⟩
      exact (eval_linearPullback ..).trans (hf _ ⟨u • x,closed.2 u x hx,rfl⟩)
    exact (eval_linearPullback M y f).symm.trans (hy _ h)
  have primeZ : (vanishingIdeal k Z).IsPrime := same ▸ inst
  have full : Submodule.span k Z=⊤ := top_unique (sp ▸ Submodule.span_mono (zeroLocus_vanishingIdeal_le (k:=k) T))
  have projective := spanningCone_projectiveIdeal closed prime span (by omega)
  obtain ⟨A,nA,finite⟩ := projectionTail_finiteOpen closed.1 nonvertex
  have dim : affineDim T=↑(d+1) := (projectionTail_dimension_of_finiteOpen closed prime nA finite).trans
    (coneDimension_of_dimDegree I projective degree)
  have dimZ : affineDim Z=↑(d+1) := (congrArg (fun M : Ideal (Poly k n) ↦ ringKrullDim (Poly k n ⧸ M)) same).trans dim
  obtain ⟨b,degreeZ,lower⟩ := spanningCone_exists_degree_ge_codimension (c:=δ-1) cone primeZ full dimZ (by omega)
  have target : IsProjectiveIdeal J := same ▸ spanningCone_projectiveIdeal cone primeZ full (by omega)
  obtain ⟨s,cs⟩ : ∃ s,complexity S s := closed.1 ▸ zeroLocus_complexity I
  obtain ⟨c,image⟩ := constructibleCoordinateImage_bound (n+1) n s Fin.succ
  have cT : complexity T c := image k S cs
  let twice := {y : Vec k n | ∃ a c : k, a≠c ∧ Fin.cons a y∈S ∧ Fin.cons c y∈S}
  obtain ⟨B,nB,uniform⟩ := constructible_constantOnPrimeOpen J pj ⟨c,cT⟩
  obtain ⟨C,nC,uniformTwo⟩ := constructible_constantOnPrimeOpen J pj (projectionTail_multipleLocus ⟨s,cs⟩)
  let D := A*B*C
  have nD : D∉J := fun h ↦ ((pj.mem_or_mem h).resolve_right nC |> pj.mem_or_mem).elim nA nB
  obtain ⟨w,hw,goodW⟩ : ∃ z∈T,eval z D≠0 := by
    by_contra! all
    exact nD all
  have split (z) (nz : eval z D≠0) : eval z A≠0 ∧ eval z B≠0 ∧ eval z C≠0 := by
    change eval z (A*B*C)≠0 at nz
    rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at nz
    exact ⟨nz.1.1,nz.1.2,nz.2⟩
  have inZ : T⊆Z := zeroLocus_vanishingIdeal_le T
  have hit (z) (hz : z∈Z) (nz : eval z D≠0) : z∈T :=
    (uniform w (inZ hw) (split w goodW).2.1 z hz (split z nz).2.1).mp hw
  have doubles (z) (hz : z∈Z) (nz : eval z D≠0) : w∈twice ↔ z∈twice :=
    uniformTwo w (inZ hw) (split w goodW).2.2 z hz (split z nz).2.2
  have ker : L.ker=k ∙ p := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem ..).mpr (by ext i;simp [L,p,Fin.succ_ne_zero]))
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x 0,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => simp [p]
    | succ i => simpa [L,p,Fin.succ_ne_zero] using (congrFun (show L x=0 from hx) i).symm
  have np : p≠0 := fun h ↦ one_ne_zero (α:=k) (by simpa [p] using congrFun h 0)
  have budget (r : ℕ) (mult : ∀ z∈Z,eval z D≠0 → r≤({x∈S | Fin.tail x=z} : Set _).ncard) :
      b*r+1≤δ+1 := by
    apply innerProjection_fibreDegreeBound I J projective target degree (same ▸ degreeZ)
      (by omega) (by omega) L p np (closed.1.ge centre) ker
      (fun x hx ↦ inZ ⟨x,closed.1.le hx,rfl⟩) _ (primeSet_boundaryDimension pj dim nD)
    intro z hz outside
    have good : eval z D≠0 := fun h ↦ outside ⟨hz,h⟩
    have f := finite z (split z good).1
    refine ⟨f.toFinset,fun x ↦ f.mem_toFinset.trans ?_,?_⟩
    · change (x∈S ∧ Fin.tail x=z) ↔ (x∈zeroLocus k I ∧ Fin.tail x=z)
      rw [show zeroLocus k I=S from closed.1]
    · exact (mult z hz good).trans_eq (Set.ncard_eq_toFinset_card _ f)
  have hi := budget 1 (fun z hz nz ↦ by
    obtain ⟨x,hx,eq⟩ := hit z hz nz
    exact (Set.ncard_pos (finite z (split z nz).1)).mpr ⟨x,hx,eq⟩)
  have correct : b=δ := by omega
  have single : w∉twice := by
    intro two
    have over := budget 2 (fun z hz nz ↦ by
      obtain ⟨a,c,ne,ha,hc⟩ := (doubles z hz nz).mp two
      apply (Set.one_lt_ncard (finite z (split z nz).1)).mpr
      refine ⟨Fin.cons a z,⟨ha,Fin.tail_cons ..⟩,Fin.cons c z,⟨hc,Fin.tail_cons ..⟩,?_⟩
      exact fun e ↦ ne (congrFun e 0))
    omega
  refine ⟨cone,primeZ,full,correct ▸ degreeZ,D,nD,?_⟩
  intro y hy good
  obtain ⟨x,hx,eq⟩ := hit y hy good
  refine ⟨x,⟨hx,eq⟩,?_⟩
  rintro z ⟨hz,t⟩
  have head : z 0=x 0 := by
    by_contra ne
    apply single ((doubles y hy good).mpr ?_)
    exact ⟨z 0,x 0,ne,t ▸ Fin.cons_self_tail z ▸ hz,eq ▸ Fin.cons_self_tail x ▸ hx⟩
  exact (Fin.cons_self_tail z).symm.trans (by rw [head,t,←eq,Fin.cons_self_tail])

theorem minimalDegree_innerProjection_axis {S : Set (Vec k (n+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d (δ+1)) (ambient : d+δ=n) (pos : 1≤δ)
    (centre : Pi.single 0 1∈S)
    (nonvertex : ∃ x∈S, ∃ t : k, Fin.cons t (Fin.tail x)∉S) :
    let Z := zeroLocus k (vanishingIdeal k (Fin.tail '' S))
    closedCone Z ∧ (vanishingIdeal k Z).IsPrime ∧ Submodule.span k Z=⊤ ∧ coneDegree Z d δ := by
  obtain ⟨cone,primeZ,full,deg,_⟩ := minimalDegree_innerProjection_fibres closed prime span degree ambient pos centre nonvertex
  exact ⟨cone,primeZ,full,deg⟩

end DimensionGrowth
