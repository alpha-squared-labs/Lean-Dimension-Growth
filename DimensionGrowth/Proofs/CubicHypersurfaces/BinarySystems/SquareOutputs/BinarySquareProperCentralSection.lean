/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareJointHeightBox
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySlopeResidual
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! When the cubic is nonzero at a point of the central space, every
binary slope section is a geometrically integral cubic. The argument
uses only the actual translation identity of the original polynomial. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

private theorem pencilVariable_geo {k : Type} [Field k] {r : ℕ} (a : ℕ) (L G : Poly k r)
    (lin : L.IsHomogeneous 1) (hom : G.IsHomogeneous (a+1)) (nz : L≠0)
    {w : Vec k r} (zero : eval w L=0) (live : eval w G≠0) :
    geoForm (a+1) (rename Fin.succ (L^a)*X 0+rename Fin.succ G) := by
  have degree : (L^a).IsHomogeneous a := by simpa only [Nat.mul_one,one_mul] using lin.pow a
  refine ⟨(degree.rename_isHomogeneous.mul (isHomogeneous_X k 0)).add hom.rename_isHomogeneous,?_⟩
  let ι := algebraMap k (Alg k)
  let l := map ι L
  let g := map ι G
  have nl : l≠0 := fun h ↦ nz ((map_injective ι ι.injective) (h.trans (map_zero (map ι)).symm))
  have deg := (lin.map ι).totalDegree nl
  have prime : Irreducible l := irreducible_of_totalDegree_eq_one deg (by
    intro d hd;apply isUnit_iff_ne_zero.mpr;rintro rfl;exact nl (MvPolynomial.ext l 0 fun a ↦ by simpa using hd a))
  have nd : ¬l∣g := by
    rintro ⟨v,h⟩
    have z := MvPolynomial.map_eval ι w L
    have y := MvPolynomial.map_eval ι w G
    change ι (eval w L)=eval (ι ∘ w) l at z
    change ι (eval w G)=eval (ι ∘ w) g at y
    rw [zero,map_zero] at z
    rw [h,map_mul,←z,zero_mul] at y
    exact live (ι.injective (y.trans ι.map_zero.symm))
  let e := finSuccEquiv (Alg k) r
  have constant (f : Poly (Alg k) r) : e (rename Fin.succ f)=Polynomial.C f := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [e,finSuccEquiv_apply]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp => simp [map_mul,hp,e,finSuccEquiv_X_succ]
  change Irreducible (map ι (rename Fin.succ (L^a)*X 0+rename Fin.succ G))
  rw [map_add,map_mul,map_X,map_rename,map_rename,map_pow]
  apply (MulEquiv.irreducible_iff e.toMulEquiv).mp
  change Irreducible (e (rename Fin.succ (l^a)*X 0+rename Fin.succ g))
  rw [map_add,map_mul,constant,constant]
  change Irreducible (Polynomial.C (l^a) * finSuccEquiv (Alg k) r (X 0)+Polynomial.C g)
  rw [finSuccEquiv_X_zero]
  exact Polynomial.irreducible_C_mul_X_add_C (pow_ne_zero _ nl) ((prime.isRelPrime_iff_not_dvd.mpr nd).pow_left)

private theorem slopeTranslationChart {K : Type} [Field K] [NumberField K] {n r : ℕ} {F : Poly K n}
    {U : Submodule K (Vec K n)} (M : SquareFrame F U) (three : finrank K U=3)
    (s : Point K 2) (b : Basis (Fin r) K (M.sourceHyperplane s)) :
    let E := frameEmbedding b
    let G := linearPullback E F
    ∃ (j : Fin 2) (L : Poly K r) (P : Vec K (r+1) →ₗ[K] Vec K r),s.rep j≠0 ∧ L.IsHomogeneous 1 ∧ L≠0 ∧
      Function.Surjective P ∧ (∀ x,eval x L=M.L (E x) j) ∧ (∀ x,eval (P x) L=eval (Fin.tail x) L) ∧
      ∀ x,eval x (rename Fin.succ (L^2)*X 0+rename Fin.succ G)=eval (P x) G := by
  classical
  let E := frameEmbedding b
  let G := linearPullback E F
  obtain ⟨j,nj⟩ : ∃ j,s.rep j≠0 := by by_contra! h;exact s.rep_ne_zero (funext h)
  obtain ⟨u,du⟩ := (show X j^2∈M.D.range from (M.quadrics three).symm ▸ (isHomogeneous_X K j).pow 2)
  have kerW (x) (hx : M.L x=0) : x∈M.sourceHyperplane s := (M.sourceHyperplane_eq s x).mpr (by rw [hx];simp)
  let p := b.equivFun ⟨u.val,kerW _ (M.ker u.property)⟩
  have inv (x : M.sourceHyperplane s) : E (b.equivFun x)=x.val := by simp [E,frameEmbedding]
  have ep : E p=u.val := inv _
  let L := linearPullback (M.L.comp E) (X j)
  have val (x : Vec K r) : eval x L=M.L (E x) j := by simp [L,eval_linearPullback]
  obtain ⟨y,sy⟩ := M.onto s.rep
  have on : y∈M.sourceHyperplane s := (M.sourceHyperplane_eq s y).mpr (by rw [sy];ring)
  have nl : L≠0 := by
    intro killed
    have atY := val (b.equivFun ⟨y,on⟩)
    rw [killed,map_zero,inv,sy] at atY
    exact nj atY.symm
  let P : Vec K (r+1) →ₗ[K] Vec K r := (LinearMap.pi (fun i : Fin r ↦ LinearMap.proj i.succ))+(LinearMap.proj (R:=K) (φ:=fun _ : Fin (r+1) ↦ K) 0).smulRight p
  have formula (x : Vec K (r+1)) : P x=Fin.tail x+x 0 • p := rfl
  have onto : Function.Surjective P := fun x ↦ ⟨Fin.cons 0 x,by rw [formula];simp⟩
  refine ⟨j,L,P,nj,homogeneous_linearPullback _ (isHomogeneous_X K j),nl,onto,val,?_,?_⟩
  · intro x
    rw [val,val,formula,E.map_add,E.map_smul,ep,M.L.map_add,M.L.map_smul,show M.L u.val=0 from M.ker u.property,smul_zero,add_zero]
  · intro x
    have eq := M.trans (E (Fin.tail x)) (x 0 • u)
    change eval (E (Fin.tail x)+(x 0) • u.val) F=_ at eq
    rw [map_smul,du,smul_eq_C_mul,map_mul,eval_C,map_pow,eval_X] at eq
    rw [eval_linearPullback (frameEmbedding b) (P x) F]
    change eval x (rename Fin.succ (L^2)*X 0+rename Fin.succ G)=eval (E (P x)) F
    rw [formula,E.map_add,E.map_smul,ep,eq]
    simp only [map_add,map_mul,eval_X,eval_rename,map_pow]
    change eval (Fin.tail x) L^2*x 0+eval (Fin.tail x) G=eval (E (Fin.tail x)) F+x 0*(M.L (E (Fin.tail x)) j)^2
    rw [val,show eval (Fin.tail x) G=eval (E (Fin.tail x)) F from eval_linearPullback ..];ring

/-- The original equation cuts out a geometrically integral cubic in
every hyperplane of the binary pencil if its central restriction is nonzero. -/
theorem sourceHyperplane_geoForm {K : Type} [Field K] [NumberField K] {n r : ℕ} {F : Poly K n}
    {U : Submodule K (Vec K n)} (M : SquareFrame F U) (three : finrank K U=3) (hom : F.IsHomogeneous 3)
    (central : ∃ z,M.L z=0 ∧ eval z F≠0) (s : Point K 2) (b : Basis (Fin r) K (M.sourceHyperplane s)) :
    geoForm 3 (linearPullback (frameEmbedding b) F) := by
  obtain ⟨j,L,P,_,linear,nl,onto,val,_,formula⟩ := slopeTranslationChart M three s b
  obtain ⟨z,cz,non⟩ := central
  have inside := (M.sourceHyperplane_eq s z).mpr (by rw [cz];simp)
  let w := b.equivFun ⟨z,inside⟩
  have ew : frameEmbedding b w=z := by simp [frameEmbedding,w]
  have original := pencilVariable_geo 2 L (linearPullback (frameEmbedding b) F) linear
    (homogeneous_linearPullback _ hom) nl (w:=w) (by rw [val,ew,cz];rfl) (by rw [eval_linearPullback,ew];exact non)
  exact surjectiveQuotient_geoForm P onto original formula

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
