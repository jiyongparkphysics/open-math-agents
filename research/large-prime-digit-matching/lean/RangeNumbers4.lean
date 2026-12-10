import RangeIndex
import RationalRecords
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace RationalSparse.Range
def tree013 : Tree := .b 7 [.b 7 [.c [7,33,4,3],.c [7,33,1,6],.c [7,1,4,22],.c [7,1,6,20],.c [7,1,4,22]],.b 7 [.c [7,4,3,36],.c [7,1,6,33],.c [7,1,4,33],.c [7,1,6,33],.c [7,4,1,33]],.b 7 [.c [7,3,4,17],.c [7,1,6,20],.c [7,1,4,33],.c [7,1,6,20],.c [7,1,4,33]],.b 7 [.c [7,4,3,17],.c [7,36,4,3],.c [7,4,1,19],.c [7,36,1,6],.c [7,4,1,19]],.b 7 [.c [7,3,4,17],.c [7,3,4,17],.c [7,1,4,36],.c [7,1,6,18],.c [7,1,4,36]]]
theorem pass013 : Refutes rec013 := from_check rec013 tree013 (by decide +kernel)
def tree015 : Tree := .b 7 [.b 7 [.c [7,9,8,33,41,22],.c [7,9,8,1,22,41],.c [7,33,41,9,1,8],.c [7,1,9,8,19,33],.c [7,1,8,9,41,33],.c [7,1,9,33,41,22],.c [7,1,8,25,20,33]],.b 7 [.c [7,9,8,33,40,19],.c [7,9,8,1,22,33],.c [7,1,8,9,41,33],.c [7,1,9,8,19,33],.c [7,1,8,9,41,33],.c [7,9,1,33,24,19],.c [7,25,1,6,24,33]],.b 7 [.c [7,9,41,8,33,18],.c [7,9,41,8,1,33],.c [7,9,41,8,1,20],.c [7,9,41,1,33,8],.c [7,9,41,1,8,18],.c [7,9,41,1,33,18],.c [7,41,33,1,8,18]],.b 7 [.c [7,9,4,40,41,19],.c [7,8,9,1,22,33],.c [7,8,1,9,41,33],.c [7,9,1,8,19,41],.c [7,8,1,9,41,40],.c [7,9,1,41,19,33],.c [7,25,1,6,33,24]],.b 7 [.c [7,9,41,8,40,20],.c [7,9,41,8,40,1],.c [7,9,41,8,1,20],.c [7,9,41,1,8,40],.c [7,9,41,1,8,18],.c [7,9,41,1,40,20],.c [7,41,40,8,1,20]],.b 7 [.c [7,8,9,41,40,22],.c [7,8,9,41,22,1],.c [7,8,1,9,41,40],.c [7,9,41,40,1,33],.c [7,8,1,9,18,40],.c [7,9,41,40,1,33],.c [7,8,1,25,18,35]],.b 7 [.c [7,9,41,8,40,33],.c [7,9,41,8,40,22],.c [7,41,9,8,1,20],.c [7,9,41,1,8,19],.c [7,41,9,1,8,18],.c [7,9,41,1,33,40],.c [7,41,40,33,1,8]]]
theorem pass015 : Refutes rec015 := from_check rec015 tree015 (by decide +kernel)
def tree029 : Tree := .b 5 [.c [5,7,17,2,3],.c [5,7,18,1,6],.c [5,7,19,1,6],.c [5,7,22,2,3],.c [5,23,1,6,18]]
theorem pass029 : Refutes rec029 := from_check rec029 tree029 (by decide +kernel)
def tree033 : Tree := .b 7 [.b 7 [.c [7,9,5,2,19,33],.c [7,9,1,10,22,41],.c [7,33,41,9,1,10],.c [7,1,9,10,21,33],.c [7,1,9,10,22,41],.c [7,1,10,21,25,18],.c [7,1,9,33,41,21]],.b 7 [.c [7,9,2,5,19,33],.c [7,9,5,26,17,34],.c [7,1,10,21,9,33],.c [7,1,9,10,21,33],.c [7,9,1,10,22,33],.c [7,25,6,1,21,33],.c [7,9,2,5,26,33]],.b 7 [.c [7,9,41,5,2,17],.c [7,9,41,1,10,18],.c [7,9,41,2,5,17],.c [7,9,41,1,10,21],.c [7,9,41,1,10,18],.c [7,41,33,1,10,18],.c [7,9,41,1,33,18]],.b 7 [.c [7,5,9,2,41,19],.c [7,5,9,41,37,17],.c [7,5,2,9,17,37],.c [7,9,41,37,1,19],.c [7,5,9,2,22,41],.c [7,5,2,17,25,26],.c [7,9,41,37,1,19]],.b 7 [.c [7,9,41,2,5,17],.c [7,9,41,5,17,34],.c [7,9,41,2,5,17],.c [7,9,41,1,10,21],.c [7,9,5,2,26,33],.c [7,25,38,5,2,17],.c [7,9,2,5,26,33]],.b 7 [.c [7,9,41,5,2,17],.c [7,9,41,5,37,17],.c [7,41,9,2,5,17],.c [7,9,41,1,10,21],.c [7,9,41,5,2,22],.c [7,1,10,21,18,33],.c [7,9,41,1,21,33]],.b 7 [.c [7,5,9,2,17,37],.c [7,9,10,1,41,22],.c [7,5,2,9,17,37],.c [7,9,41,42,1,10],.c [7,9,5,2,22,41],.c [7,10,1,41,22,21],.c [7,9,41,22,2,5]]]
theorem pass033 : Refutes rec033 := from_check rec033 tree033 (by decide +kernel)
def tree034 : Tree := .b 7 [.b 7 [.c [7,33,3,10,21],.c [7,33,1,6,26],.c [7,1,10,22,21],.c [7,1,6,26,19],.c [7,1,10,19,18],.c [7,1,6,21,18]],.b 7 [.c [7,34,2,3,21],.c [7,34,3,10,22],.c [7,1,10,21,22],.c [7,1,6,19,26],.c [7,2,5,19,26],.c [7,2,3,21,22]],.b 7 [.c [7,3,10,18,21],.c [7,3,10,17,22],.c [7,35,1,10,21],.c [7,3,2,26,17],.c [7,35,1,10,18],.c [7,3,2,21,22]],.b 7 [.c [7,5,6,18,19],.c [7,5,6,17,26],.c [7,5,2,22,17],.c [7,37,1,6,19],.c [7,5,2,19,26],.c [7,37,1,6,18]],.b 7 [.c [7,3,10,21,18],.c [7,6,5,17,26],.c [7,38,1,6,21],.c [7,3,2,17,26],.c [7,38,1,10,18],.c [7,6,1,21,18]],.b 7 [.c [7,5,6,19,18],.c [7,10,3,17,22],.c [7,5,2,17,22],.c [7,42,1,6,19],.c [7,10,1,19,18],.c [7,42,1,6,18]]]
theorem pass034 : Refutes rec034 := from_check rec034 tree034 (by decide +kernel)
def tree035 : Tree := .b 9 [.b 9 [.c [5,6,19,33,42],.c [1,10,9,22,35],.b 9 [.c [5,2,37,34],.c [1,10,22,37],.c [6,5,49,34],.c [1,10,21,53],.c [9,1,10,51],.c [1,21,22,9]],.c [9,37,26,38,1],.c [9,1,10,33,18],.c [9,1,21,22,34]],.b 9 [.c [5,2,9,17,34],.c [9,5,19,26,33],.b 9 [.c [54,33,9,2],.c [1,10,22,9],.c [6,5,33,50],.c [1,10,21,9],.c [9,22,5,33],.c [1,6,21,33]],.c [9,34,37,1,10],.c [9,1,10,33,38],.c [9,26,38,33,2]],.b 9 [.c [9,33,2,5,42],.c [9,1,10,22,33],.b 9 [.c [49,3,10,21],.c [50,1,9,10],.c [9,49,10,37],.c [1,6,49,21],.c [9,49,1,58],.c [50,9,1,22]],.c [9,1,10,21,33],.b 9 [.c [50,9,42,2],.c [9,5,19,49],.c [9,49,38,5],.c [9,50,1,10],.c [9,1,10,49],.c [9,50,2,5]],.c [9,1,33,21,22]],.b 9 [.c [5,6,37,19,34],.c [5,9,37,17,22],.c [9,10,42,18,33],.c [9,37,34,1,10],.c [9,1,33,42,10],.c [9,5,2,33,26]],.b 9 [.c [9,5,2,17,34],.c [9,5,17,26,34],.b 9 [.c [33,9,50,2],.c [9,1,10,22],.c [9,33,50,5],.c [1,6,33,21],.c [9,49,1,10],.c [1,6,33,21]],.c [9,1,10,21,33],.c [9,1,10,33,38],.c [9,2,5,33,26]],.b 9 [.c [5,9,37,17,2],.c [9,10,1,37,22],.c [9,5,17,37,34],.c [9,42,10,1,21],.c [9,1,10,37,18],.c [9,37,38,2,5]]]
theorem pass035 : Refutes rec035 := from_check rec035 tree035 (by decide +kernel)
def tree044 : Tree := .b 9 [.c [9,19,18,10,21],.b 9 [.c [9,2,5,19],.c [9,34,35,1],.c [9,34,35,10],.c [9,2,19,21],.c [9,34,26,35]],.b 9 [.c [3,33,2,5],.c [9,1,10,18],.c [9,33,18,10],.c [9,1,10,21],.c [9,1,33,18]],.b 9 [.c [9,5,2,19],.c [9,5,19,18],.c [9,37,35,10],.c [9,37,35,1],.c [9,37,26,35]],.b 9 [.c [9,2,5,19],.c [9,10,1,35],.c [9,42,2,5],.c [9,10,1,34],.c [9,42,1,18]]]
theorem pass044 : Refutes rec044 := from_check rec044 tree044 (by decide +kernel)
def tree060 : Tree := .b 2 [.c [2,7,10,17,3],.c [2,7,10,1,9],.c [2,23,10,1,9],.c [2,7,10,25,1],.c [2,26,7,1,9]]
theorem pass060 : Refutes rec060 := from_check rec060 tree060 (by decide +kernel)
def tree061 : Tree := .c [1,2,3,7,10]
theorem pass061 : Refutes rec061 := from_check rec061 tree061 (by decide +kernel)
def tree082 : Tree := .b 6 [.b 6 [.c [6,7,39,10,42],.c [6,7,39,10,42],.c [6,7,39,10,42],.c [6,10,42,23,1],.c [6,7,39,10,42],.c [6,7,39,26,1]],.b 6 [.c [6,7,39,10,42],.c [6,7,39,10,42],.c [6,7,39,10,42],.c [6,10,42,23,1],.c [6,7,39,10,42],.c [6,7,39,26,1]],.b 6 [.c [6,7,39,10,42],.c [6,7,39,10,42],.c [6,7,39,10,42],.c [6,10,42,23,1],.c [6,7,39,10,42],.c [6,7,39,26,1]],.c [6,23,10,1,8,18],.b 6 [.c [6,7,39,10,42],.c [6,7,39,10,42],.c [6,7,39,10,42],.c [6,10,42,23,8],.c [6,7,39,10,42],.c [6,7,39,26,8]],.c [6,26,7,1,8,18]]
theorem pass082 : Refutes rec082 := from_check rec082 tree082 (by decide +kernel)
def tree095 : Tree := .b 7 [.c [7,10,17,2],.c [7,10,1,4],.c [7,10,20,1],.c [7,26,1,4]]
theorem pass095 : Refutes rec095 := from_check rec095 tree095 (by decide +kernel)
def tree096 : Tree := .b 10 [.b 10 [.c [10,33,8],.c [10,33,1],.c [10,1,8],.c [10,1,33]],.b 10 [.c [10,8,33],.c [10,1,8],.c [10,1,8],.c [10,1,33]],.b 10 [.c [10,4,40],.c [10,8,1],.c [10,1,8],.c [10,1,33]],.b 10 [.c [10,8,40],.c [10,8,1],.c [10,40,1],.c [10,40,1]]]
theorem pass096 : Refutes rec096 := from_check rec096 tree096 (by decide +kernel)
def tree103 : Tree := .b 6 [.c [6,7,9,17,2,5],.b 7 [.c [7,6,9,39,10],.c [7,9,39,5,26],.c [7,6,9,41,1],.c [7,9,22,10,21],.c [7,25,2,5,26],.c [7,9,1,39,33]],.c [6,7,9,21,1,10],.c [6,23,9,1,10,18],.c [25,7,6,2,5,17],.c [7,9,6,26,2,5]]
theorem pass103 : Refutes rec103 := from_check rec103 tree103 (by decide +kernel)
def tree105 : Tree := .b 6 [.c [6,9,17,2,5],.b 9 [.c [9,6,2,5],.c [9,6,1,10],.c [9,6,1,10],.c [9,22,26,5],.c [9,6,2,5]],.c [6,9,21,1,10],.c [25,6,2,5,17],.c [9,6,26,2,5]]
theorem pass105 : Refutes rec105 := from_check rec105 tree105 (by decide +kernel)
def tree107 : Tree := .c [1,2,5,7]
theorem pass107 : Refutes rec107 := from_check rec107 tree107 (by decide +kernel)
def tree111 : Tree := .b 7 [.c [7,9,17,2,5],.c [7,9,18,1,10],.c [7,9,21,1,10],.c [7,25,1,10,18],.c [7,9,26,2,5]]
theorem pass111 : Refutes rec111 := from_check rec111 tree111 (by decide +kernel)
def tree117 : Tree := .c [1,2,6,7,8,10]
theorem pass117 : Refutes rec117 := from_check rec117 tree117 (by decide +kernel)
def tree123 : Tree := .c [1,2,6,9,10]
theorem pass123 : Refutes rec123 := from_check rec123 tree123 (by decide +kernel)
def tree131 : Tree := .c [1,2,8,10]
theorem pass131 : Refutes rec131 := from_check rec131 tree131 (by decide +kernel)
def tree132 : Tree := .b 5 [.b 5 [.c [5,7,39,33,8,9],.c [5,1,7,39,33,9],.c [5,1,7,39,33,9],.c [5,1,7,39,33,9],.c [5,1,23,33,9,4],.c [5,1,7,39,33,9],.c [5,1,7,39,33,4]],.b 5 [.c [5,7,39,17,41,9],.c [5,1,7,39,33,9],.c [5,7,39,1,33,9],.c [5,7,39,1,33,9],.c [5,23,1,33,9,41],.c [5,7,39,1,33,4],.c [5,7,39,1,33,25]],.b 5 [.c [5,7,39,17,4,9],.c [5,7,39,1,33,9],.c [5,7,39,1,33,9],.c [5,7,39,1,33,4],.c [5,23,1,33,4,9],.c [5,7,39,1,33,4],.c [5,7,39,1,33,4]],.c [5,7,1,9,19,4,24],.c [5,23,1,9,4,19,24],.b 5 [.c [5,7,39,8,9,17],.c [5,7,39,1,33,8],.c [5,7,39,1,33,8],.c [5,7,39,1,33,8],.c [5,23,8,33,1,9],.c [5,7,33,41,36,1],.c [5,7,39,1,33,8]],.b 5 [.c [5,7,39,9,4,17],.c [5,7,39,1,9,33],.c [5,7,39,1,9,8],.c [5,7,39,1,9,4],.c [5,23,1,9,4,24],.c [5,7,39,1,9,4],.c [5,7,39,1,33,41]]]
theorem pass132 : Refutes rec132 := from_check rec132 tree132 (by decide +kernel)
def tree140 : Tree := .b 4 [.c [4,8,5,7,17,3],.c [4,5,7,8,1,9],.c [4,21,7,8,1,9],.c [4,23,5,8,1,9],.c [5,7,24,1,9,19],.c [4,5,7,8,25,1]]
theorem pass140 : Refutes rec140 := from_check rec140 tree140 (by decide +kernel)
def tree148 : Tree := .b 7 [.b 7 [.c [7,33,8,9,40],.c [7,1,33,9,41],.c [7,1,33,9,8],.c [7,1,33,9,4],.c [7,1,33,9,4],.c [7,1,33,4,24]],.b 7 [.c [7,17,41,9,4],.c [7,1,33,9,41],.c [7,1,33,9,41],.c [7,1,33,9,41],.c [7,1,33,4,9],.c [7,1,33,25,38]],.b 7 [.c [7,17,4,9,22],.c [7,1,33,9,4],.c [7,1,33,9,8],.c [7,1,33,4,9],.c [7,1,33,4,9],.c [7,1,33,4,36]],.c [7,1,9,19,4,24],.b 7 [.c [7,8,9,17,40],.c [7,1,33,8,9],.c [7,1,33,8,9],.c [7,1,33,8,9],.c [7,1,33,9,41],.c [7,1,33,8,40]],.b 7 [.c [7,9,4,17,24],.c [7,1,9,33,41],.c [7,1,9,8,20],.c [7,1,9,4,24],.c [7,1,9,4,33],.c [7,1,33,41,40]]]
theorem pass148 : Refutes rec148 := from_check rec148 tree148 (by decide +kernel)
def tree161 : Tree := .b 7 [.c [7,8,17,9,5,6,26],.c [7,8,1,9,21,10,22],.c [7,8,1,9,6,19,26],.c [7,8,1,9,5,19,26],.c [7,24,1,9,5,6,19],.c [7,8,25,1,5,6,26],.c [7,8,1,9,5,6,26]]
theorem pass161 : Refutes rec161 := from_check rec161 tree161 (by decide +kernel)
def tree168 : Tree := .c [1,3,5,7,8,10]
theorem pass168 : Refutes rec168 := from_check rec168 tree168 (by decide +kernel)
def tree173 : Tree := .b 6 [.c [6,7,8,17,3],.c [7,8,6,9,1],.c [6,23,8,1,9],.c [24,7,1,9,6],.c [7,8,6,25,1]]
theorem pass173 : Refutes rec173 := from_check rec173 tree173 (by decide +kernel)
def tree174 : Tree := .b 6 [.c [6,7,8,10,17,3],.c [7,8,6,9,1,10],.c [6,23,8,10,1,9],.c [24,7,10,1,9,6],.c [7,8,6,25,10,1],.c [6,26,7,8,1,9]]
theorem pass174 : Refutes rec174 := from_check rec174 tree174 (by decide +kernel)
def tree189 : Tree := .c [1,4,5,6,10]
theorem pass189 : Refutes rec189 := from_check rec189 tree189 (by decide +kernel)
def tree199 : Tree := .c [1,4,6,7,8]
theorem pass199 : Refutes rec199 := from_check rec199 tree199 (by decide +kernel)
def tree211 : Tree := .c [1,4,7,8,10]
theorem pass211 : Refutes rec211 := from_check rec211 tree211 (by decide +kernel)
def tree219 : Tree := .c [1,5,6,7,9,10]
theorem pass219 : Refutes rec219 := from_check rec219 tree219 (by decide +kernel)
def tree227 : Tree := .c [1,6,7,8,9]
theorem pass227 : Refutes rec227 := from_check rec227 tree227 (by decide +kernel)
def tree235 : Tree := .c [1,8,10]
theorem pass235 : Refutes rec235 := from_check rec235 tree235 (by decide +kernel)
def tree241 : Tree := .b 7 [.b 7 [.c [7,9,5,4,19,34],.c [7,9,2,10,21,36],.c [7,9,2,10,22,35],.c [7,9,2,10,21,36],.c [7,2,9,10,41,20],.c [7,25,3,4,26,36],.c [7,4,9,5,26,36]],.b 7 [.c [7,9,41,5,4,18],.c [7,9,41,4,5,18],.c [7,9,41,2,10,20],.c [7,9,41,2,10,21],.c [7,9,41,2,10,20],.c [7,25,35,36,21,3],.c [7,9,41,2,34,20]],.b 7 [.c [7,9,4,5,19,41],.c [7,4,5,9,19,41],.c [7,9,5,19,41,26],.c [7,4,9,36,41,19],.c [7,36,41,9,2,10],.c [7,4,5,25,26,18],.c [7,4,9,5,26,36]],.b 7 [.c [7,5,9,4,41,19],.c [7,5,4,9,41,19],.c [7,5,9,41,19,20],.c [7,9,41,19,2,10],.c [7,5,4,9,41,26],.c [7,5,4,25,18,26],.c [7,9,41,37,2,19]],.b 7 [.c [7,9,41,4,5,18],.c [7,9,41,4,5,18],.c [7,9,41,5,18,36],.c [7,9,41,2,10,21],.c [7,9,41,2,10,20],.c [7,41,36,4,5,18],.c [7,9,41,2,19,20]],.b 7 [.c [7,9,41,5,4,18],.c [7,9,41,4,5,18],.c [7,9,41,5,37,19],.c [7,9,41,2,10,19],.c [7,41,9,2,10,20],.c [7,41,37,36,26,4],.c [7,9,41,2,19,37]],.b 7 [.c [7,5,9,4,18,36],.c [7,5,4,9,18,36],.c [7,9,10,2,41,22],.c [7,9,41,42,2,10],.c [7,10,2,9,20,37],.c [7,10,2,20,25,21],.c [7,9,41,42,2,19]]]
theorem pass241 : Refutes rec241 := from_check rec241 tree241 (by decide +kernel)
def tree249 : Tree := .b 3 [.b 9 [.c [9,3,8,5,34],.b 9 [.c [3,9,8,5],.c [9,8,5,37],.c [3,9,2,10],.c [3,9,2,8],.c [3,9,2,10],.c [3,9,2,8]],.c [9,3,2,10,24],.c [9,3,2,8,34],.c [9,3,2,10,24],.c [9,3,2,8,34]],.b 9 [.c [9,3,8,5,40],.c [9,19,18,10,24],.c [9,3,40,34,41],.c [9,3,2,8,34],.c [9,3,41,2,10],.c [9,3,2,8,34]],.b 9 [.c [9,3,5,8,18],.c [9,19,18,37,8],.c [9,3,37,18,40],.c [9,3,41,2,8],.c [9,3,2,10,24],.c [9,3,41,2,8]],.b 3 [.c [9,40,3,5,41],.c [9,3,41,40,34],.c [9,3,2,21,40],.c [3,9,41,40,2],.c [25,40,2,3,26],.c [3,9,41,8,2]],.b 25 [.c [3,9,8,5,19],.c [9,8,18,19,24],.c [3,9,18,19,5],.c [3,9,2,19,8],.c [3,9,18,2,10],.c [3,9,8,42,21]],.b 3 [.c [9,3,40,37,5],.c [9,3,41,5,20],.c [9,3,41,2,8],.c [3,9,41,2,10],.c [25,2,3,24,42],.c [3,9,41,2,8]]]
theorem pass249 : Refutes rec249 := from_check rec249 tree249 (by decide +kernel)
def tree255 : Tree := .b 3 [.c [3,7,18,4],.c [3,7,2,8],.c [3,23,2,8],.c [3,7,24,2]]
theorem pass255 : Refutes rec255 := from_check rec255 tree255 (by decide +kernel)
def tree266 : Tree := .b 2 [.c [2,7,19,5,6],.c [2,7,21,3,10],.c [2,7,22,3,10],.c [2,23,3,10,21],.c [2,7,26,5,6]]
theorem pass266 : Refutes rec266 := from_check rec266 tree266 (by decide +kernel)
def tree271 : Tree := .c [2,3,5,7,8,9,10]
theorem pass271 : Refutes rec271 := from_check rec271 tree271 (by decide +kernel)
def tree279 : Tree := .c [2,3,5,10]
theorem pass279 : Refutes rec279 := from_check rec279 tree279 (by decide +kernel)
def tree291 : Tree := .c [2,3,7,8,10]
theorem pass291 : Refutes rec291 := from_check rec291 tree291 (by decide +kernel)
def tree306 : Tree := .b 9 [.b 9 [.c [9,34,38,4],.c [9,2,10,22],.c [9,34,21,38],.c [9,34,38,5],.c [9,2,22,26]],.c [9,22,18,5,26],.b 9 [.c [9,5,4,37],.c [9,2,10,22],.c [9,37,2,10],.c [9,37,2,10],.c [9,5,4,34]],.b 9 [.c [9,4,5,18],.c [6,36,2,10],.c [9,2,10,21],.c [9,36,18,5],.c [9,4,5,26]],.b 9 [.c [9,5,4,18],.c [9,10,2,22],.c [9,42,21,38],.c [9,42,38,5],.c [9,42,38,4]]]
theorem pass306 : Refutes rec306 := from_check rec306 tree306 (by decide +kernel)
def tree313 : Tree := .c [2,4,5,7,9]
theorem pass313 : Refutes rec313 := from_check rec313 tree313 (by decide +kernel)
def tree322 : Tree := .b 7 [.c [7,18,8,6,25],.c [7,2,8,9,22],.c [7,2,8,20,9],.c [7,24,2,6,25],.c [7,25,2,6,8]]
theorem pass322 : Refutes rec322 := from_check rec322 tree322 (by decide +kernel)
def tree323 : Tree := .b 7 [.c [7,10,18,8,6,25],.c [7,10,2,8,9,22],.c [7,10,2,8,20,9],.c [7,10,24,2,6,25],.c [7,10,25,2,6,8],.c [7,26,2,8,20,6]]
theorem pass323 : Refutes rec323 := from_check rec323 tree323 (by decide +kernel)
def tree327 : Tree := .b 2 [.c [2,10,20,6],.c [2,10,4,9],.c [2,10,25,4],.c [2,26,4,9]]
theorem pass327 : Refutes rec327 := from_check rec327 tree327 (by decide +kernel)
def tree335 : Tree := .c [2,5,6,7,8]
theorem pass335 : Refutes rec335 := from_check rec335 tree335 (by decide +kernel)
def tree343 : Tree := .c [2,5,7,8]
theorem pass343 : Refutes rec343 := from_check rec343 tree343 (by decide +kernel)
def tree351 : Tree := .c [2,6,9]
theorem pass351 : Refutes rec351 := from_check rec351 tree351 (by decide +kernel)
def tree365 : Tree := .b 9 [.b 9 [.c [9,8,5,35,20],.c [9,3,10,24,21],.c [9,3,8,26,37],.c [9,35,3,10,24],.c [9,3,10,24,42],.c [9,3,8,26,37]],.b 9 [.c [9,8,5,19,36],.c [9,3,10,21,24],.c [9,3,8,26,37],.c [9,3,10,24,35],.c [9,3,10,22,35],.c [9,3,8,26,37]],.b 9 [.c [9,8,5,19,36],.c [9,3,10,24,42],.c [9,3,8,20,26],.c [9,3,10,24,42],.c [9,10,3,22,35],.c [9,3,8,26,35]],.b 9 [.c [9,8,40,5,19],.c [9,3,10,21,24],.c [9,3,8,40,26],.c [9,3,10,37,24],.c [9,3,10,35,24],.c [9,8,3,40,26]],.b 9 [.c [9,8,5,19,37],.c [9,3,8,21,35],.c [9,8,3,21,35],.c [9,40,8,35,3],.c [9,3,10,22,36],.c [9,3,8,21,35]],.b 9 [.c [9,10,42,4,19],.c [9,10,3,42,24],.c [9,3,8,40,20],.c [9,42,8,36,3],.c [9,10,3,37,40],.c [9,3,8,40,21]]]
theorem pass365 : Refutes rec365 := from_check rec365 tree365 (by decide +kernel)
def tree372 : Tree := .c [3,4,5,7,9]
theorem pass372 : Refutes rec372 := from_check rec372 tree372 (by decide +kernel)
def tree378 : Tree := .b 9 [.b 9 [.c [9,8,35],.c [9,3,8],.c [9,3,8],.c [9,3,35]],.c [9,3,8,20],.b 9 [.c [9,8,40],.c [9,3,8],.c [9,3,8],.c [9,3,35]],.b 9 [.c [9,8,40],.c [9,8,3],.c [9,3,8],.c [9,3,40]]]
theorem pass378 : Refutes rec378 := from_check rec378 tree378 (by decide +kernel)
def tree380 : Tree := .b 3 [.c [3,20,6],.c [3,4,9],.c [3,25,4]]
theorem pass380 : Refutes rec380 := from_check rec380 tree380 (by decide +kernel)
def tree385 : Tree := .c [3,4,9,10]
theorem pass385 : Refutes rec385 := from_check rec385 tree385 (by decide +kernel)
def tree397 : Tree := .c [3,5,7,9]
theorem pass397 : Refutes rec397 := from_check rec397 tree397 (by decide +kernel)
def tree403 : Tree := .b 5 [.c [5,7,8,20,6],.c [5,7,8,4,9],.c [5,23,8,4,9],.c [5,24,7,4,9],.c [5,7,8,25,4]]
theorem pass403 : Refutes rec403 := from_check rec403 tree403 (by decide +kernel)
def tree409 : Tree := .b 6 [.c [6,20,5,8],.c [6,21,4,10],.c [6,24,4,10],.c [6,26,5,8]]
theorem pass409 : Refutes rec409 := from_check rec409 tree409 (by decide +kernel)
def tree411 : Tree := .c [4,5,8,9]
theorem pass411 : Refutes rec411 := from_check rec411 tree411 (by decide +kernel)
def tree426 : Tree := .c [4,7,10]
theorem pass426 : Refutes rec426 := from_check rec426 tree426 (by decide +kernel)
def tree434 : Tree := .c [5,6,7,8,9,10]
theorem pass434 : Refutes rec434 := from_check rec434 tree434 (by decide +kernel)
def tree442 : Tree := .c [5,6,8,10]
theorem pass442 : Refutes rec442 := from_check rec442 tree442 (by decide +kernel)
def tree450 : Tree := .c [7,8,9]
theorem pass450 : Refutes rec450 := from_check rec450 tree450 (by decide +kernel)
theorem passBatch4 : ∀ b ∈ batch4, Refutes b := by
  refine List.forall_mem_cons.mpr ⟨pass013,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass015,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass029,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass033,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass034,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass035,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass044,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass060,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass061,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass082,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass095,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass096,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass103,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass105,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass107,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass111,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass117,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass123,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass131,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass132,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass140,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass148,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass161,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass168,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass173,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass174,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass189,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass199,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass211,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass219,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass227,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass235,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass241,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass249,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass255,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass266,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass271,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass279,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass291,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass306,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass313,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass322,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass323,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass327,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass335,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass343,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass351,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass365,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass372,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass378,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass380,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass385,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass397,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass403,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass409,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass411,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass426,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass434,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass442,?_⟩
  refine List.forall_mem_cons.mpr ⟨pass450,?_⟩
  simp

end RationalSparse.Range
