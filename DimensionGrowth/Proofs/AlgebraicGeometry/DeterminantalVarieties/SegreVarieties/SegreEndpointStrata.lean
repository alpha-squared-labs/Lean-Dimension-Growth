/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSingleIncidence
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Codimensions of the large trilinear fibres in the eight original
displacement and output coordinates. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

private def segreRulingOutput (side : Bool) (p : Vec k 4) (w : Vec k 2) : Vec k 4 :=
  if side then binarySegre w (back (m:=2) p) else binarySegre (front (n:=2) p) w

private def segreRulingPairs (side : Bool) : Set (Vec k (4+4)) :=
  {z | ∃ w,back (m:=4) z=segreRulingOutput side (front (n:=4) z) w}

theorem trilinear_threeDimensional_ruling (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (p v : Vec k 4) (nz : M.mapValue p≠0)
    (dim : 3≤affineDim (twoEndpointFiber M p v)) :
    (∃ V : Vec k 2,v=binarySegre (front (n:=2) p) V) ∨
    (∃ X : Vec k 2,v=binarySegre X (back (m:=2) p)) := by
  let P : Vec k 2 := front (n:=2) p
  let Y : Vec k 2 := back (m:=2) p
  have eq : M.mapValue p=binarySegre P Y := (tensor p).trans (binarySegre_blocks p).symm
  have np : P≠0 := by
    intro zero
    apply nz
    rw [eq,zero]
    funext i
    fin_cases i <;> simp [binarySegre]
  have ny : Y≠0 := by
    intro zero
    apply nz
    rw [eq,zero]
    funext i
    fin_cases i <;> simp [binarySegre]
  apply segreOutputDet_ruling P Y np ny v
  · simpa only [one_smul,zero_smul,add_zero] using trilinear_threeDimensional_pencil M tensor p v dim 1 0
  · simpa only [eq,one_smul] using trilinear_threeDimensional_pencil M tensor p v dim 1 1

private theorem segreRulingPairs_dimension (side : Bool) : dimAtMost (segreRulingPairs (k:=k) side) 6 := by
  let p (i : Fin 4) : Poly k (4+2) := X (i.castAdd 2)
  let w (j : Fin 2) : Poly k (4+2) := X (j.natAdd 4)
  let v : Fin 4 → Poly k (4+2) := if side then ![w 0*p 2,w 0*p 3,w 1*p 2,w 1*p 3]
    else ![p 0*w 0,p 0*w 1,p 1*w 0,p 1*w 1]
  let G := Fin.append p v
  let U := (Set.univ : Set (Vec k 4))
  apply dimAtMost_subset (T:=parametrizedImage U G)
  · rintro z ⟨a,ha⟩
    refine ⟨front (n:=4) z,Set.mem_univ _,a,funext fun i ↦ ?_⟩
    cases i using Fin.addCases with
    | left i => simp [G,p,front]
    | right j =>
      change eval _ (G (j.natAdd 4))=back (m:=4) z j
      rw [show G (j.natAdd 4)=v j from Fin.append_right p v j,ha]
      have ep (i : Fin 4) : eval (Fin.append (front (n:=4) z) a) (p i)=front (n:=4) z i := by simp [p]
      have ew (i : Fin 2) : eval (Fin.append (front (n:=4) z) a) (w i)=a i := by simp [w]
      cases side <;> fin_cases j <;> simp [v,segreRulingOutput,binarySegre,ep,ew] <;> exact Or.inl rfl
  · exact dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension U G).trans_eq (by rw [affineDim_univ]; rfl))

private def segreAxisPairs (k : Type) [Field k] : Set (Vec k (4+4)) :=
  {z | segreFourValues (front (n:=4) z)=0 ∧ segreOutputDet (back (m:=4) z)=0}

private theorem segreAxisPairs_dimension : dimAtMost (segreAxisPairs k) 5 := by
  let U : Chart k 4 := ⟨List.ofFn (segrePolynomial k),[]⟩
  let D : Poly k 4 := X 0*X 3-X 1*X 2
  let V : Chart k 4 := ⟨[D],[]⟩
  have u (p : Vec k 4) : p∈U.carrier ↔ segreFourValues p=0 := by
    change (_ ∧ _) ↔ _
    simp only [U,List.forall_mem_ofFn_iff,segrePolynomial_eval,List.not_mem_nil,false_implies,
      implies_true,and_true,funext_iff,Pi.zero_apply]
  have v (w : Vec k 4) : w∈V.carrier ↔ segreOutputDet w=0 := by simp [V,D,Chart.carrier,segreOutputDet]
  have nz : D≠0 := by
    intro zero
    have vanish := congrArg (eval (![1,0,0,1] : Vec k 4)) zero
    simp [D] at vanish
  have du : dimAtMost U.carrier 2 := dimAtMost_subset (fun p hp ↦ (u p).mp hp) segreFour_zeroFibre_dimension
  have dv : dimAtMost V.carrier 3 := dimAtMost_subset (fun w hw ↦ hw.1 D (by simp [V])) (hypersurface_dimAtMost nz)
  apply dimAtMost_subset _ (U.product_dimension V (d:=2) (e:=3) du dv)
  exact fun z hz ↦ (U.product_mem V z).mpr ⟨(u _).mpr hz.1,(v _).mpr hz.2⟩

/-- A frequency proportional to the displacement output leaves one
scalar parameter over the four unrestricted displacement coordinates. -/
theorem trilinear_proportional_codim (M : NormalForms k 4 4) :
    codimAtLeast {z : Vec k (4+4) | ∃ c : k,back (m:=4) z=c • M.mapValue (front (n:=4) z)} 3 := by
  let P (i : Fin 4) : Poly k (4+1) := X (i.castAdd 1)
  let Q (i : Fin 4) : Poly k (4+1) := X ((0:Fin 1).natAdd 4)*rename (Fin.castAdd 1) (M.outputs i)
  let G := Fin.append P Q
  let U := (Set.univ : Set (Vec k 4))
  refine Or.inr ⟨by decide,(affineDim_mono (T:=parametrizedImage U G) ?_).trans
    ((parametrizedImage_dimension U G).trans_eq (by rw [affineDim_univ]; rfl))⟩
  rintro z ⟨c,eq⟩
  refine ⟨front (n:=4) z,Set.mem_univ _,![c],funext fun i ↦ ?_⟩
  cases i using Fin.addCases with
  | left i => simp [G,P,front]
  | right i =>
    change eval _ (G (i.natAdd 4))=back (m:=4) z i
    rw [show G (i.natAdd 4)=Q i from Fin.append_right P Q i,eq]
    change eval _ (X ((0:Fin 1).natAdd 4)*rename (Fin.castAdd 1) (M.outputs i))=c*eval (front (n:=4) z) (M.outputs i)
    rw [map_mul,eval_X,Fin.append_right,eval_rename]
    exact congrArg (fun w ↦ c*eval w (M.outputs i)) (funext (Fin.append_left (front (n:=4) z) ![c]))

/-- For three-dimensional or larger fibres with zero displacement
output there are two conditions on p and one determinant condition on v. -/
theorem trilinear_threeDimensional_zeroOutput_codim (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) :
    codimAtLeast {z : Vec k (4+4) | M.mapValue (front (n:=4) z)=0 ∧
      3≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))} 3 := by
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=5) (dimAtMost_subset ?_ segreAxisPairs_dimension)⟩
  rintro z ⟨hz,dim⟩
  exact ⟨(tensor _).symm.trans hz,by simpa only [one_smul,zero_smul,add_zero] using
    trilinear_threeDimensional_pencil M tensor _ _ dim 1 0⟩

/-- Every three-dimensional or larger trilinear endpoint fibre costs
at least two conditions on the original pair (p,v). -/
theorem trilinear_threeDimensional_codim (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) :
    codimAtLeast {z : Vec k (4+4) | 3≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))} 2 := by
  have axis : dimAtMost (segreAxisPairs k) 6 := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost (d:=5) segreAxisPairs_dimension).trans (by decide))
  have cover := dimAtMost_union axis (dimAtMost_union (segreRulingPairs_dimension (k:=k) false)
    (segreRulingPairs_dimension (k:=k) true))
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=6) (dimAtMost_subset ?_ cover)⟩
  intro z hz
  change 3≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z)) at hz
  by_cases base : M.mapValue (front (n:=4) z)=0
  · refine Or.inl ⟨(tensor _).symm.trans base,?_⟩
    simpa only [one_smul,zero_smul,add_zero] using trilinear_threeDimensional_pencil M tensor _ _ hz 1 0
  · exact Or.inr (trilinear_threeDimensional_ruling M tensor _ _ base hz)

/-- The nonzero centre cannot furnish a four-dimensional component.
There must be a zero centre and the displacement output vanishes. -/
theorem trilinear_fourDimensional_centre (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (p v : Vec k 4)
    (hz : 4≤affineDim (twoEndpointFiber M p v)) : M.mapValue p=0 ∧ (zeroCentreEndpointFiber M p v).Nonempty := by
  obtain ⟨non,_,fixed⟩ := trilinear_centreDimensions M tensor p v
  have high : ¬dimAtMost (zeroCentreEndpointFiber M p v) (3:ℕ) := by
    intro small
    rw [twoEndpointFiber_splitCentre] at hz
    exact (by decide : ¬(4:WithBot ℕ∞)≤3) (hz.trans (affineDim_le_of_dimAtMost (d:=3) (dimAtMost_union non small)))
  constructor
  · by_contra nz
    exact high (fixed nz)
  · by_contra empty
    exact high (Or.inl (Set.not_nonempty_iff_eq_empty.mp empty))

/-- A four-dimensional fibre can only occur on the simultaneous
zero-output, zero-frequency locus in the original eight parameters. -/
theorem trilinear_fourDimensional_codim (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) :
    codimAtLeast {z : Vec k (4+4) | 4≤affineDim (twoEndpointFiber M (front (n:=4) z) (back (m:=4) z))} 6 :=
  codim_subset (fun z hz ↦ trilinear_fourDimensional_centre M tensor (front (n:=4) z) (back (m:=4) z) hz)
    (trilinear_zeroCentre_codim M tensor).2 le_rfl

end DimensionGrowth
