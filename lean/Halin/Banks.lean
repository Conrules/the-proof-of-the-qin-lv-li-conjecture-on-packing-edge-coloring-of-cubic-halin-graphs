import Halin.Banks.Row00
import Halin.Banks.Row01
import Halin.Banks.Row02
import Halin.Banks.Row03
import Halin.Banks.Row04
import Halin.Banks.Row05
import Halin.Banks.Row06
import Halin.Banks.Row07
import Halin.Banks.Row08
import Halin.Banks.Row09
import Halin.Banks.Row10
import Halin.Banks.Row11
import Halin.Banks.Row12
import Halin.Banks.Row13
import Halin.Banks.Row14
import Halin.Banks.Row15
import Halin.Banks.Row16
import Halin.Banks.Row17
import Halin.Banks.Row18
import Halin.Banks.Row19

namespace Halin.Banks

theorem closed (i j : Index) :
    ∀ x ∈ (bank (target i j)).toList, ∃ w, Code.Witnesses (bank i) (bank j) x w := by
  fin_cases i
  · exact verifiedRow0 j
  · exact verifiedRow1 j
  · exact verifiedRow2 j
  · exact verifiedRow3 j
  · exact verifiedRow4 j
  · exact verifiedRow5 j
  · exact verifiedRow6 j
  · exact verifiedRow7 j
  · exact verifiedRow8 j
  · exact verifiedRow9 j
  · exact verifiedRow10 j
  · exact verifiedRow11 j
  · exact verifiedRow12 j
  · exact verifiedRow13 j
  · exact verifiedRow14 j
  · exact verifiedRow15 j
  · exact verifiedRow16 j
  · exact verifiedRow17 j
  · exact verifiedRow18 j
  · exact verifiedRow19 j

end Halin.Banks
