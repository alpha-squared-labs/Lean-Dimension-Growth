/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularBoundary
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourKernelMotion
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! The rank-five transverse quadric has one vertex direction. An
active section polar makes the boundary of a general contact space
singular. Every such contact point is the sum of two singular vectors,
and one fixed vertex coordinate can be set to zero in the second. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- Normalizing one active coordinate of the radical gives
zero-dimensional fibres of the off-hyperplane singular set over the
three normal coordinates. -/
theorem sevenfold_normalizedSingular_dimension {F : Poly k 9} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k 9)} (flag : normalFlag F A S H 5)
    (N : Vec k 9 →ₗ[k] Vec k 3) (ker : N.ker=S)
    (da : finrank k A=1) {a : Vec k 9} (ha : a∈A) {i : Fin 9} (ai : a i≠0) :
    dimAtMost {z∈singularCone F \ (H:Set _ ) | z i=0} 3 := by
  let T := {z∈singularCone F \ (H:Set (Vec k 9)) | z i=0}
  let U : Chart k 9 := ⟨[X i],[]⟩
  obtain ⟨m,complex⟩ := normalFlag_singularOff_constructible hom flag
  obtain ⟨b,db⟩ := U.exists_bound
  have ct : ∃ c,complexity T c := by
    have eq : T=(singularCone F \ (H:Set (Vec k 9))) ∩ U.carrier := by
      ext z; simp [T,U,Chart.carrier]
    exact ⟨_,eq ▸ complex.inter (Chart.complexity_carrier db)⟩
  have na : a≠0 := fun eq ↦ ai (congrFun eq i)
  have full : k ∙ a=A := Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem ..).mpr ha)
    ((finrank_span_singleton na).trans da.symm)
  have bound := linearProjection_fibre_dimension T ct N (e:=0) (by
    intro w
    apply dimAtMost_zero_of_finite
    apply Set.Subsingleton.finite
    rintro x ⟨hx,hxw⟩ z ⟨hz,hzw⟩
    have diff : x-z∈S := ker ▸ (show x-z∈N.ker from by rw [LinearMap.mem_ker,map_sub,hxw,hzw,sub_self])
    have rad := normalFlag_singularDifference hom flag hz.1.1 hx.1.1 hz.1.2 diff
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (full.symm ▸ rad)
    have zero := congrFun hc i
    change c*a i=x i-z i at zero
    rw [hx.2,hz.2,sub_zero] at zero
    exact sub_eq_zero.mp (hc.symm.trans (by rw [(mul_eq_zero.mp zero).resolve_right ai,zero_smul])))
  apply dimAtMost_of_affineDim_le
  have size : affineDim T≤affineDim (N '' T) := by simpa only [Nat.cast_zero,add_zero] using bound
  exact size.trans ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 3))

/-- Every large contact space reports a singular secant with one
endpoint on a singular boundary and the other endpoint off H with its
chosen vertex coordinate zero. -/
theorem sevenfold_rankFive_contactSecant {F : Poly k 9} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    {A S H L : Submodule k (Vec k 9)} (flag : normalFlag F A S H 5)
    (ds : finrank k S=6) (da : finrank k A=1) {a : Vec k 9} (ha : a∈A) {i : Fin 9} (ai : a i≠0)
    {u x : Vec k 9} (sec : u∈sectionVertexSpace F H) (active : eval x (polar F u)≠0)
    (out : x∉H) (dl : 4≤finrank k L) (contact : linearGaussContact F x L) :
    ∃ (t z : Vec k 9), t∈L ⊓ H ∧ t∈S ∧
      ((L ⊓ H : Submodule k (Vec k 9)):Set _)⊆singularCone F ∧ ¬L ⊓ H≤S ∧
      z∈singularCone F ∧ z∉H ∧ z i=0 ∧ t+z=x := by
  let W := L ⊓ S
  let M := (hessian F x).mulVecLin
  let g := gradientAt F x
  have ug : u ⬝ᵥ g≠0 := fun zero ↦ active ((eval_polar_eq_dot_gradient ..).trans zero)
  have ng : g≠0 := fun zero ↦ ug (by rw [zero,dotProduct_zero])
  have sing : ((L ⊓ H : Submodule k (Vec k 9)):Set _)⊆singularCone F := by
    intro z hz
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (contact.2.2 _ hz.1)
    have zero : u ⬝ᵥ gradientAt F z=0 := (eval_polar_eq_dot_gradient ..).symm.trans (sec.2 z hz.2)
    rw [←hc,dotProduct_smul,smul_eq_mul] at zero
    have gone : gradientAt F z=0 := hc.symm.trans (by rw [(mul_eq_zero.mp zero).resolve_right ug,zero_smul])
    exact ⟨contact.2.1 z hz.1,fun j ↦ congrFun gone j⟩
  have onS (s : Vec k 9) (hs : s∈S) : eval s F=0 := (mul_eq_zero.mp ((cubic_selfPolar hom s).symm.trans
    (normalFlag_sectionTangents flag hs (flag.2.1 hs)))).resolve_left (by norm_num)
  have noTop : L ⊔ S≠⊤ := by
    intro total
    obtain ⟨p,hp,pF⟩ := irreducibleCubic_properHyperplane (m:=8) F hom irr H (Nat.succ.inj flag.2.2.1)
    obtain ⟨w,hw,s,hs,eq⟩ := Submodule.mem_sup.mp (show p∈L ⊔ S from total.symm ▸ Submodule.mem_top)
    have wh : w∈H := by have h := H.sub_mem hp (flag.2.1 hs); rwa [←eq,add_sub_cancel_right] at h
    have sw := sing (show w∈L ⊓ H from ⟨hw,wh⟩)
    have zero : eval w (polar F s)=0 := by rw [eval_polar_eq_dot_gradient,show gradientAt F w=0 from funext sw.2]; exact dotProduct_zero _
    exact pF (by rw [←eq,cubic_add_polars hom,sw.1,onS s hs,zero,normalFlag_sectionTangents flag hs wh,add_zero,add_zero,add_zero])
  have along (s : Vec k 9) (hs : s∈W) : M s∈k ∙ g := by
    have inside := (k ∙ g).sub_mem
      ((k ∙ g).sub_mem (contact.2.2 _ (L.add_mem contact.1 hs.1)) (contact.2.2 _ hs.1)) (contact.2.2 _ contact.1)
    rw [cubicGradient_add hom] at inside
    simpa [g,M] using inside
  have ksub : W ⊓ M.ker≤A := fun s hs ↦ offCentre_orthogonal_mem_radical hom flag out hs.1.2 (fun w _ ↦ by
    rw [show hessian F x *ᵥ s=0 from hs.2,dotProduct_zero])
  have msub : W.map M≤k ∙ g := by rintro _ ⟨s,hs,rfl⟩; exact along s hs
  have rM := (Submodule.finrank_mono msub).trans_eq (finrank_span_singleton ng)
  have rK := (Submodule.finrank_mono ksub).trans_eq da
  have dimW := subspace_map_nullity M W
  have cap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr noTop)
  rw [finrank_top,finrank_fin_fun] at cap
  have dims := Submodule.finrank_sup_add_finrank_inf_eq L S
  change finrank k (L ⊔ S : Submodule k (Vec k 9))+finrank k W=_ at dims
  have lower : 2≤finrank k W := by omega
  have upper : finrank k W≤2 := dimW.symm.le.trans (add_le_add rM rK)
  have two : finrank k W=2 := upper.antisymm lower
  have base : 1≤finrank k (W ⊓ M.ker : Submodule k (Vec k 9)) := by
    have eq : finrank k (W.map M)+finrank k (W ⊓ M.ker : Submodule k (Vec k 9))=2 := dimW.trans two
    have bd : finrank k (W.map M)≤1 := rM
    omega
  have allA : W ⊓ M.ker=A := Submodule.eq_of_le_of_finrank_eq ksub ((rK.antisymm base).trans da.symm)
  have aW : a∈W ⊓ M.ker := allA.symm ▸ ha
  have miss : ¬L ⊓ H≤S := by
    intro incl
    have eq : L ⊓ H=W := le_antisymm (le_inf inf_le_left incl) (inf_le_inf_left L (flag.2.1))
    have ranks := Submodule.finrank_sup_add_finrank_inf_eq L H
    have top := (Submodule.finrank_le (L ⊔ H)).trans_eq (finrank_fin_fun k)
    have dh : finrank k H+1=9 := flag.2.2.1
    rw [eq,two] at ranks
    omega
  obtain ⟨s,sw,nz⟩ := Set.not_subset.mp (show ¬W≤M.ker from fun h ↦ by
    have := Submodule.finrank_mono (show W≤A from fun t ht ↦ ksub ⟨ht,h ht⟩); omega)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (along s sw)
  have nc : c≠0 := fun eq ↦ nz (show M s=0 from hc.symm.trans (by rw [eq,zero_smul]))
  let t₀ := c⁻¹ • s
  let t := t₀+((x i-t₀ i)/a i) • a
  have wt : t∈W := W.add_mem (W.smul_mem _ sw) (W.smul_mem _ aW.1)
  have th : t∈L ⊓ H := ⟨wt.1,flag.2.1 wt.2⟩
  have Mt : hessian F x *ᵥ t=g := by
    change M (c⁻¹ • s+_ • a)=g
    rw [map_add,map_smul,map_smul,show M a=0 from aW.2,smul_zero,add_zero,←hc,inv_smul_smul₀ nc]
  have zi : (x-t) i=0 := by
    change x i-(t₀ i+((x i-t₀ i)/a i)*a i)=0
    rw [div_mul_cancel₀ _ ai]; ring
  have zero : gradientAt F (x-t)=0 := by
    rw [sub_eq_add_neg,cubicGradient_add hom,mulVec_neg,Mt,show gradientAt F (-t)=0 from funext (sing ((L ⊓ H).neg_mem th)).2]
    exact add_zero _ |>.trans (add_neg_cancel g)
  exact ⟨t,x-t,th,wt.2,sing,miss,⟨contact.2.1 _ (L.sub_mem contact.1 th.1),fun j ↦ congrFun zero j⟩,
    fun h ↦ out (by simpa using H.add_mem h th.2),zi,add_sub_cancel ..⟩

end DimensionGrowth
