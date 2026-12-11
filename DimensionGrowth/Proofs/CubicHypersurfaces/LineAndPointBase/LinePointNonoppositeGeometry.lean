/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointEndpointBoundary
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointZeroCentreStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointNonzeroCentre
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The nonopposite endpoint incidence of the count with a base line and isolated points on a common
geometric open. The ordinary, threefold and fourfold strata and the
fourfold coefficient span are measured in the original coordinates. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}

def pairedDomain (M : NormalForms k 4 f) (O : Set (Vec k 4)) (p : Vec k 4) (v : Vec k f) :=
  retained O p (fullEndpointFiber M p v)

omit [IsAlgClosed k] in
private theorem partition (M : NormalForms k 4 f) (O : Set (Vec k 4)) (p : Vec k 4) (v : Vec k f) :
    pairedDomain M O p v=
      ((retained O p (nonzeroCentreEndpointFiber M p v) ∪ retained O p (oneZeroEndpointFiber M p v)) ∪
      retained O p (twoZeroEndpointsFiber M p v)) ∪ retained O p (zeroCentreEndpointFiber M p v) := by
  rw [pairedDomain,fullEndpointFiber_partition,twoEndpointFiber_splitCentre]
  ext z
  simp only [retained,Set.mem_ofPred_eq,Set.mem_union]
  tauto

private theorem embedRays_codim (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) :
    codimAtLeast {z : Vec k (4+f) | front z∈externalRays M U ∧ (back z : Vec k f)=0} (f+3) := by
  let G : Fin (4+f) → Poly k (4+0) := Fin.append (fun i ↦ X (i.castAdd 0)) (fun _ ↦ 0)
  have sub : {z : Vec k (4+f) | front z∈externalRays M U ∧ (back z : Vec k f)=0}⊆
      parametrizedImage (externalRays M U) G := by
    rintro z ⟨on,v⟩
    refine ⟨front z,on,Fin.elim0,?_⟩
    funext i
    cases i using Fin.addCases with
    | left i => simp [G,front]
    | right i => change eval _ (G (i.natAdd 4))=back z i;rw [v];simp [G]
  refine Or.inr ⟨by omega,?_⟩
  rw [show 4+f-(f+3)=1 by omega]
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension _ G).trans
    (by simpa using affineDim_le_of_dimAtMost (externalRays_dimension M U fin)))

omit [IsAlgClosed k] in
/-- Restrict an arbitrary four-dimensional irreducible component of a
masked set to a covering piece whose complement has dimension at most three. -/
private theorem topOnPiece {n : ℕ} {S C A B : Set (Vec k n)} (top : topComponent S C 4)
    (cover : S⊆A∪B) (low : dimAtMost A (3:ℕ)) : topComponent B C 4 := by
  have ideals : vanishingIdeal k A⊓vanishingIdeal k B≤vanishingIdeal k C := by
    intro g hg x hx
    exact top.2.2.2 hx g fun y hy ↦ (cover hy).elim (hg.1 y) (hg.2 y)
  rcases top.2.1.inf_le.mp ideals with bad|good
  · have inside : C⊆zeroLocus k (vanishingIdeal k A) := fun x hx P hP ↦ bad hP x hx
    have bound := affineDim_mono inside
    rw [top.2.2.1,show affineDim (zeroLocus k (vanishingIdeal k A))=affineDim A by
      rw [affineDim,(vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le A)).antisymm (le_vanishingIdeal_zeroLocus _)];rfl] at bound
    exact ((by decide : ¬(4:WithBot ℕ∞)≤3) (bound.trans (affineDim_le_of_dimAtMost low))).elim
  exact ⟨top.1,top.2.1,top.2.2.1,fun x hx P hP ↦ good hP x hx⟩

private theorem dimensionOnCover {n d : ℕ} {S A B : Set (Vec k n)} (cover : S⊆A∪B)
    (large : ((d+1:ℕ) : WithBot ℕ∞)≤affineDim S) :
    ((d+1:ℕ) : WithBot ℕ∞)≤affineDim A ∨ ((d+1:ℕ) : WithBot ℕ∞)≤affineDim B := by
  by_cases lowA : dimAtMost A d
  · by_cases lowB : dimAtMost B d
    · have h := large.trans (affineDim_le_of_dimAtMost (dimAtMost_subset cover (dimAtMost_union lowA lowB)))
      exact (False.elim ((by exact_mod_cast Nat.not_succ_le_self d : ¬((d+1:ℕ):WithBot ℕ∞)≤d) h))
    exact Or.inr (affineDim_ge_succ_of_not_dimAtMost _ lowB)
  exact Or.inl (affineDim_ge_succ_of_not_dimAtMost _ lowA)

/-- All retained nonopposite intersections have dimension at most four.
For any further mask and any surviving fourfold, its displacement and
frequency cost f+3 conditions and its coefficient map spans five directions. -/
theorem fourfoldGeometry_of_small [NeZero (2:k)] (M : NormalForms k 4 f) (levels : ∀ y≠0,affineDim (M.fiber y)≤1)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (fin : (M.base \ linearPoints U).Finite)
    (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U) :
    (∀ p v,dimAtMost (pairedDomain M O p v) 4) ∧
    codimAtLeast {z : Vec k (4+f) | 4≤affineDim (pairedDomain M O (front z) (back z))} (f+3) ∧
    ∀ p v S C,S⊆pairedDomain M O p v → topComponent S C 4 →
      5≤finrank k (outputDirections (pairCoefficients M p) C) := by
  let ordinary (p v) := ((retained O p (nonzeroCentreEndpointFiber M p v) ∪ retained O p (oneZeroEndpointFiber M p v)) ∪
    retained O p (twoZeroEndpointsFiber M p v))
  let Z (p v) := retained O p (zeroCentreEndpointFiber M p v)
  have eq (p v) : pairedDomain M O p v=ordinary p v∪Z p v := partition M O p v
  have small (p v) : dimAtMost (ordinary p v) (3:ℕ) := by
    apply dimAtMost_union _ (twoZero M U fin O off p v).1
    apply dimAtMost_union (dimAtMost_subset (S:=retained O p (nonzeroCentreEndpointFiber M p v)) (fun _ h ↦ h.1) (quaternaryNonzeroCentre_dimension M
      levels p v))
    exact dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost (d:=2) (oneZero M U fin O off p v)).trans (by decide))
  have hi (p v) (h : 4≤affineDim (pairedDomain M O p v)) : 4≤affineDim (Z p v) := by
    rcases dimensionOnCover (d:=3) (eq p v).le h with o|z
    · exact ((by decide : ¬(4:WithBot ℕ∞)≤3) (o.trans (affineDim_le_of_dimAtMost (small p v)))).elim
    exact z
  have force (p v) (h : 4≤affineDim (pairedDomain M O p v)) : (p∉U ∧ M.mapValue p=0) ∧ v=0 :=
    fourDimensionalDisplacement M U two line fin p v (S:=Z p v) (fun _ h ↦ h.1) (hi p v h)
  refine ⟨fun p v ↦ ?_,codim_subset (fun z hz ↦ force _ _ hz) (externalZeroFrequency_codim M U fin) le_rfl,?_⟩
  · rw [eq]
    exact dimAtMost_union (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost (small p v)).trans (by decide)))
      (dimAtMost_subset (fun _ h ↦ h.1) (zeroCentreEndpointFiber_freeU_dimAtMost M p v 2 (zeroLevel M U two fin)))
  intro p v S C sub top
  have topZ := topOnPiece top (sub.trans (eq p v).le) (small p v)
  let B := {z∈Z p v | centrePoint p z∈U}
  have dichotomy : Z p v⊆{z∈zeroCentreEndpointFiber M p v | centrePoint p z∉U}∪B := by
    intro z hz;by_cases centre : centrePoint p z∈U
    · exact Or.inr ⟨hz,centre⟩
    · exact Or.inl ⟨hz.1,centre⟩
  have topB := topOnPiece topZ dichotomy (externalCentres M U fin p v)
  have lower : 4≤affineDim (Z p v) := by
    have closed := affineDim_mono topZ.2.2.2
    rw [topZ.2.2.1,show affineDim (zeroLocus k (vanishingIdeal k (Z p v)))=affineDim (Z p v) by
      rw [affineDim,(vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _)).antisymm (le_vanishingIdeal_zeroLocus _)];rfl] at closed
    exact closed
  obtain ⟨⟨out,root⟩,_⟩ := fourDimensionalDisplacement M U two line fin p v (S:=Z p v) (fun _ h ↦ h.1) lower
  exact planeComponent_fiveDirections M U two line fin p out root B C topB fun z hz ↦
    ⟨right_ne_zero_of_mul hz.1.1.1.1,hz.2⟩

/-- The five- and six-output Segre systems satisfy the small-fibre hypothesis. -/
theorem fourfoldGeometry [NeZero (2:k)] (M : NormalForms k 4 f) (many : 5≤f)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (fin : (M.base \ linearPoints U).Finite) (pts : (M.base \ linearPoints U).Nonempty)
    (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U) :
    (∀ p v,dimAtMost (pairedDomain M O p v) 4) ∧
    codimAtLeast {z : Vec k (4+f) | 4≤affineDim (pairedDomain M O (front z) (back z))} (f+3) ∧
    ∀ p v S C,S⊆pairedDomain M O p v → topComponent S C 4 →
      5≤finrank k (outputDirections (pairCoefficients M p) C) := 
  fourfoldGeometry_of_small M (smallFibres M many ⟨U,two,line,fin,pts⟩) U two line fin O off

/-- The lower exceptional strata of the very same two-endpoint open,
before introducing the coefficient displacement and normal twist. -/
theorem ordinaryGeometry_of_small [NeZero (2:k)] (rows : Claim.fourNormalRows) (M : NormalForms k 4 f)
    (four : 4≤f) (levels : ∀ y≠0,affineDim (M.fiber y)≤1) (gen : M.genericallyFinite) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U) :
    codimAtLeast {z : Vec k (4+f) | 2≤affineDim (pairedDomain M O (front z) (back z))} (f-4) ∧
    codimAtLeast {z : Vec k (4+f) | 3≤affineDim (pairedDomain M O (front z) (back z))} (f-1) := by
  have n := retainedNonzeroCentre_of_small rows M levels gen O
  refine ⟨Or.inr ⟨by omega,?_⟩,?_⟩
  · rw [show 4+f-(f-4)=8 by omega]
    apply affineDim_le_of_dimAtMost (d:=8)
    apply dimAtMost_subset _ (quaternaryFullEndpoints_largeFibres_dimension M)
    intro z hz
    exact hz.trans (affineDim_mono (show pairedDomain M O _ _⊆fullEndpointFiber M _ _ from fun _ h ↦ h.1))
  apply codim_subset _ (codimAtLeast_union (codimAtLeast_union n.2 (codim_subset Set.Subset.rfl (embedRays_codim M U fin) (by omega : f-1≤f+3)))
    (zeroCentre_occurrence_codim M)) le_rfl
  intro z large
  let p : Vec k 4 := front z
  let v : Vec k f := back z
  rcases dimensionOnCover (d:=2) (partition M O p v).le large with other|zero
  · rcases dimensionOnCover (d:=2) Set.Subset.rfl other with nx|both
    · rcases dimensionOnCover (d:=2) Set.Subset.rfl nx with nonzero|one
      · exact Or.inl (Or.inl ((affineDim_le_of_dimAtMost (d:=3) (n.1 p v)).antisymm nonzero))
      exact ((by decide : ¬(3:WithBot ℕ∞)≤2) (one.trans (affineDim_le_of_dimAtMost (d:=2) (oneZero M U fin O off p v)))).elim
    exact Or.inl (Or.inr ((twoZero M U fin O off p v).2 both))
  apply Or.inr
  rcases (zeroCentreEndpointFiber M p v).eq_empty_or_nonempty with e|h
  · have empty : dimAtMost (retained O p (zeroCentreEndpointFiber M p v)) (2:ℕ) := dimAtMost_subset (fun _ h ↦ h.1) (Or.inl e)
    exact ((by decide : ¬(3:WithBot ℕ∞)≤2) (zero.trans (affineDim_le_of_dimAtMost empty))).elim
  exact h

/-- For five or more outputs the nonzero-fibre bound is automatic. -/
theorem ordinaryGeometry [NeZero (2:k)] (rows : Claim.fourNormalRows) (M : NormalForms k 4 f)
    (many : 5≤f) (gen : M.genericallyFinite) (U : Submodule k (Vec k 4)) (two : finrank k U=2)
    (line : linearPoints U⊆M.base) (fin : (M.base \ linearPoints U).Finite)
    (pts : (M.base \ linearPoints U).Nonempty) (O : Set (Vec k 4)) (off : ∀ x∈O,x∉U) :
    codimAtLeast {z : Vec k (4+f) | 2≤affineDim (pairedDomain M O (front z) (back z))} (f-4) ∧
    codimAtLeast {z : Vec k (4+f) | 3≤affineDim (pairedDomain M O (front z) (back z))} (f-1) := 
  ordinaryGeometry_of_small rows M (by omega) (smallFibres M many ⟨U,two,line,fin,pts⟩) gen U fin O off

end DimensionGrowth.LinePoint
