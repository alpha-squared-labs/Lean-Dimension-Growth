/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayPartition
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFreeSupport
import Mathlib.Algebra.MvPolynomial.Funext
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFreeSupport

/-! The displacement codimension at a free ray in the count for pencils regular modulo the common
radical. The lost rank in the tangent displacement equations equals the dimension of their
intersection with the common radical. The binary normal equations recover that dimension on the
transverse locus. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {N : ℕ}

private theorem binaryThree [Infinite k] [NeZero (2:k)] {Q : Poly k 2} (hom : Q.IsHomogeneous 2)
    (q p : Vec k 2) (apart : q 0*p 1-q 1*p 0≠0) (hq : eval q Q=0) (hp : eval p Q=0)
    (both : eval (q+p) Q=0) : Q=0 := by
  have inc := quadric_normalIncrement hom q p
  rw [both,hq,hp,zero_add,add_zero] at inc
  apply MvPolynomial.funext
  intro t
  obtain ⟨a,b,rfl⟩ := Pencil.parameterCoordinates q p apart t
  rw [quadric_normalIncrement hom,hom.eval_smul,hom.eval_smul,hq,hp,mul_zero,mul_zero,zero_add,add_zero,
    mulVec_smul,smul_dotProduct,dotProduct_smul,←inc,smul_zero,smul_zero,map_zero]

private theorem transverseOutput_dimension [Infinite k] [NeZero (2:k)] (P : Pencil k N)
    (active : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0) (L : Submodule k (Vec k N))
    (sub : L≤P.commonRadical) (q p : Vec k 2) (apart : q 0*p 1-q 1*p 0≠0)
    (atQ : ∀ a∈L,eval q (radicalOutput P a)=0) (atP : ∀ a∈L,eval p (radicalOutput P a)=0) :
    finrank k L≤1 := by
  let v : Vec k N := fun i ↦ eval (q+p) (P.b i)
  let Z := (dotProductEquiv k (Fin N) v).comp L.subtype
  have inj : Function.Injective Z := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    change (x:Vec k N)=0
    by_contra nz
    apply active x (sub x.property) nz
    apply binaryThree (output_hom P x) q p apart (atQ _ x.property) (atP _ x.property)
    rw [output_eval]
    exact hx
  simpa using Z.finrank_le_finrank_of_injective inj

private theorem member_restriction_rank (P : Pencil k N) (q p : Vec k 2)
    (apart : q 0*p 1-q 1*p 0≠0) (T : Submodule k (Vec k N)) (sub : T≤(P.matrix q).mulVecLin.ker) :
    let J := (P.matrix p).mulVecLin.domRestrict T
    finrank k J.range+finrank k (T⊓P.commonRadical : Submodule k (Vec k N))=finrank k T := by
  intro J
  have same : J.ker.map T.subtype=T⊓P.commonRadical := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x.property,?_⟩
      change x.val∈P.commonRadical
      rw [Pencil.commonRadical,Submodule.mem_iInf]
      intro t
      obtain ⟨a,b,rfl⟩ := Pencil.parameterCoordinates q p apart t
      change (P.matrix (a • q+b • p)) *ᵥ x.val=0
      rw [P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,
        show (P.matrix q)*ᵥx.val=0 from sub x.property,show (P.matrix p)*ᵥx.val=0 from hx,smul_zero,smul_zero,zero_add]
    · rintro ⟨ht,hr⟩
      exact ⟨⟨v,ht⟩,(iInf_le (fun t : Vec k 2 ↦ (P.matrix t).mulVecLin.ker) p) hr,rfl⟩
  have dim := (Submodule.equivMapOfInjective T.subtype T.subtype_injective J.ker).finrank_eq
  rw [same] at dim
  rw [←dim]
  exact J.finrank_range_add_finrank_ker

private theorem displacement_fibre [Infinite k] [NeZero (2:k)] (P : Pencil k N)
    (q p : Vec k 2) (apart : q 0*p 1-q 1*p 0≠0) (T : Submodule k (Vec k N)) (sub : T≤(P.matrix q).mulVecLin.ker) :
    dimAtMost {d : Vec k N | ∀ w∈T,dot ((2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))) w=0}
      (N-(finrank k T-finrank k (T⊓P.commonRadical : Submodule k (Vec k N))) : ℕ) := by
  let J := (P.matrix p).mulVecLin.domRestrict T
  let W := coordinateAnnihilator J.range
  have rk := member_restriction_rank P q p apart T sub
  change finrank k J.range+_=finrank k T at rk
  have dims := coordinateAnnihilator_rank J.range
  change finrank k J.range+finrank k W=N at dims
  rw [show N-(finrank k T-finrank k (T⊓P.commonRadical : Submodule k (Vec k N)))=finrank k W by omega]
  apply fibreDimension_of_sub_mem W
  intro d hd e he
  apply (mem_coordinateAnnihilator _ _).mpr
  rintro _ ⟨w,rfl⟩
  have first := hd w.val w.property
  have last := he w.val w.property
  have sym : (P.matrix p).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have asDot (a b : Vec k N) : dot a b=a ⬝ᵥ b := rfl
  simp only [asDot,add_dotProduct,smul_dotProduct,smul_eq_mul] at first last
  change (d-e) ⬝ᵥ (P.matrix p) *ᵥ w.val=0
  rw [sub_dotProduct,sym.dotProduct_mulVec_comm (x:=d),sym.dotProduct_mulVec_comm (x:=e),
    dotProduct_comm w.val ((P.matrix p) *ᵥ d),dotProduct_comm w.val ((P.matrix p) *ᵥ e)]
  apply (mul_eq_zero.mp _).resolve_left (NeZero.ne (2:k))
  linear_combination first-last

/-- For a free scale, the actual displacement cut has codimension dim T.
Two independent radical outputs in T cannot vanish at both transverse
normal directions. One such output cuts the normal plane by its quadric. -/
theorem freeRayShifts_dimension [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (active : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0) (q : Vec k 2)
    (T : Submodule k (Vec k N)) (sub : T≤(P.matrix q).mulVecLin.ker)
    (atQ : ∀ a∈T,eval q (radicalOutput P a)=0) :
    dimAtMost (freeRayShifts F q T) ((2+(N-finrank k T):ℕ):ℤ) := by
  let L := T⊓P.commonRadical
  let S := freeRayShifts F q T
  let Z := {p : Vec k 2 | q 0*p 1-q 1*p 0≠0 ∧ ∀ a∈L,eval p (radicalOutput P a)=0}
  have head (d : Vec k N) (p : Vec k 2) : front (n:=2) (Fin.append d p)=d := funext (Fin.append_left d p)
  have tail (d : Vec k N) (p : Vec k 2) : back (m:=N) (Fin.append d p)=p := funext (Fin.append_right d p)
  have test (d : Vec k N) (p : Vec k 2) (live : Fin.append d p∈S) :
      q 0*p 1-q 1*p 0≠0 ∧ ∀ w∈T,dot ((2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))) w=0 := by
    obtain ⟨apart,grad⟩ := live
    rw [ZeroCentre.tangentGradient P hom model,head,tail] at grad
    exact ⟨by rwa [tail] at apart,(mem_coordinateAnnihilator _ _).mp grad⟩
  have base (h : Vec k (N+2)) (live : h∈S) : back (m:=N) h∈Z := by
    let p := back (m:=N) (n:=2) h
    obtain ⟨apart,van⟩ := test (front (n:=2) h) p (by rw [show Fin.append (front (n:=2) h) p=h from Fin.append_castAdd_natAdd];exact live)
    refine ⟨apart,fun w hw ↦ ?_⟩
    have eq := van w hw.1
    have kill : (P.matrix p) *ᵥ w=0 := (iInf_le (fun t : Vec k 2 ↦ (P.matrix t).mulVecLin.ker) p) hw.2
    have sym : (P.matrix p).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
    have dot0 (d : Vec k N) : ((P.matrix p)*ᵥd) ⬝ᵥ w=0 := by
      rw [dotProduct_comm,sym.dotProduct_mulVec_comm,kill,dotProduct_zero]
    rw [output_eval]
    change (((2:k) • ((P.matrix p)*ᵥ(front (n:=2) h))+(fun i ↦ eval p (P.b i))) ⬝ᵥ w)=0 at eq
    change (fun i ↦ eval p (P.b i)) ⬝ᵥ w=0
    simpa only [add_dotProduct,smul_dotProduct,dot0,smul_zero,zero_add] using eq
  by_cases big : 2≤finrank k L
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro h hh
    obtain ⟨apart,van⟩ := base h hh
    have le := transverseOutput_dimension P active L inf_le_right q _ apart (fun w hw ↦ atQ w hw.1) van
    omega
  have zd : dimAtMost Z (2-finrank k L : ℕ) := by
    by_cases zero : finrank k L=0
    · rw [zero];exact dimAtMost_of_affineDim_le _ ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 2))
    obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (by omega : 1≤finrank k L))
    rw [show 2-finrank k L=1 by omega]
    exact dimAtMost_subset (fun p hp ↦ hp.2 w hw) (hypersurface_dimAtMost (d:=1) (active w hw.2 nw))
  have tN : finrank k T≤N := by simpa using T.finrank_le
  have lT : finrank k L≤finrank k T := Submodule.finrank_mono inf_le_left
  have num : 2-finrank k L+(N-(finrank k T-finrank k L))=2+(N-finrank k T) := by omega
  rw [←num]
  apply incidence_dimension_over_tail (d:=2-finrank k L) (e:=N-(finrank k T-finrank k L)) S
    ⟨_,shiftChart F hom q T⟩ Z zd base
  intro p
  by_cases apart : q 0*p 1-q 1*p 0≠0
  · exact dimAtMost_subset (fun d live ↦ (test d p live).2) (displacement_fibre P q p apart T sub)
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun d h ↦ apart (test d p h).1)

end DimensionGrowth.RegularRadical
