import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main
import GaussianModel.Foundations.MovingDivisors.Construction
import GaussianModel.Foundations.MovingDivisors.GenericPoint
import GaussianModel.Foundations.MovingDivisors.ThinLayers

noncomputable section
namespace GaussianFoundations.Curve
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z)

instance : MovingDivisors c := (Build.nonempty c).some

instance [MovingDivisors c] : PurePlaces c where
  share_near := c.eventually_share
  regular_near := c.eventually_regular
  exact_near := c.eventually_exact
  close_near := c.eventually_close
  coe_part D _ := D.part_eq
  mass_part := Div.eventually_mass_part
  exists_pure := exists_pureOn
  exists_chain l k off := (Div.exists_reach l k off).imp fun _ ⟨n, h⟩ => ⟨n, fun a b o p =>
    have ⟨n, E, s, _, mono, first, last, mem, h, sum⟩ := h a b o p
    ⟨n, E, s, mono, first, last, mem, fun a l => (h a l).1, fun k => (Finset.sum_le_sum fun a l => (h a (Finset.mem_range.1 l)).2 k).trans sum⟩⟩
  exists_layer := Div.exists_thin_layer c

end GaussianFoundations.Curve
